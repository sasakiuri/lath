import unittest

from tools.parity_editor import commands, placements


class EditorReadings(unittest.TestCase):
    def setUp(self):
        self.commands = [{"command": "lean4.displayGoal", "title": "Display Goal"}]
        self.package = {"contributes": {"commands": self.commands, "keybindings": []}}
        self.sources = {
            "src/utils/leanEditorProvider.ts": "commands.registerTextEditorCommand(\n command,",
            "src/infoview.ts": "lean.registerLeanEditorCommand('lean4.displayGoal',",
        }

    def test_forwarding(self):
        observed = commands(self.package, self.sources)
        self.assertEqual(observed, {"lean4.displayGoal": {
            "path": "src/infoview.ts", "line": 1, "handler": "LeanEditorCommand",
            "title": "Display Goal",
        }})

    def test_duplicate_or_missing(self):
        self.commands.append(self.commands[0])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            commands(self.package, self.sources)
        self.commands.pop()
        self.sources["extra.ts"] = "commands.registerCommand('lean4.displayGoal',"
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            commands(self.package, self.sources)
        self.sources["extra.ts"] = "commands.registerCommand(unclassified,"
        with self.assertRaisesRegex(ValueError, "Unknown"):
            commands(self.package, self.sources)
        self.sources.pop("extra.ts")
        self.sources.pop("src/infoview.ts")
        with self.assertRaisesRegex(ValueError, "missing"):
            commands(self.package, self.sources)

    def test_menu_actions(self):
        menus = {"commandPalette": [{"command": "lean4.view"}],
                 "title": [{"submenu": "detail"}],
                 "detail": [{"command": "lean4.view"}]}
        package = {"contributes": {"menus": menus, "submenus": [{"id": "detail"}]}}
        actions = ["lean4.view"]
        self.assertEqual(placements(package, actions)[actions[0]],
                         [["commandPalette", 0], ["detail", 0]])
        with self.assertRaisesRegex(ValueError, "Palette"):
            placements(package, [*actions, "lean4.extra"])
        menus["detail"].append({"command": "lean4.missing"})
        with self.assertRaisesRegex(ValueError, "Unknown action"):
            placements(package, actions)
        menus["detail"].pop()
        menus["title"].clear()
        with self.assertRaisesRegex(ValueError, "Missing submenu"):
            placements(package, actions)

    def test_unregistered_shortcut(self):
        self.package["contributes"]["keybindings"].append({"command": "lean4.renamed"})
        with self.assertRaisesRegex(ValueError, "shortcut"):
            commands(self.package, self.sources)
