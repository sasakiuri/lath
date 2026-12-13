"""Explicit check for an independently approved public fixture packet."""

import unittest

from tools.fixture_intake import verify


class IndependentFixtureTests(unittest.TestCase):
    def test_signed_pairs(self):
        verify()
