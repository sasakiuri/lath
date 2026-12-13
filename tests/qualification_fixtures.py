"""S04. Only a real independently approved packet can pass this suite."""

import unittest

from tools.fixture_intake import verify


class IndependentFixtureTests(unittest.TestCase):
    def test_signed_pairs(self):
        verify()
