"""Explicit check for an externally authenticated public study packet."""

import os
import unittest

from tools.evaluation_manifest import verify


class FreezeTests(unittest.TestCase):
    def test_signed_manifest(self):
        verify(os.environ.get("LATH_E02_TRUST_SHA256"))
