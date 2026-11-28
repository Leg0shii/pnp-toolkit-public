"""astore: the finished-file store (watch/store.py). Sorted first, so a stored statement never reaches a generator:
a hit is a lookup plus a module rename, run inline (fast), outside the per-round cap and the background limit."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import store

NAME = "astore"
TRUSTED = True
DESC = "Finished proof from our store of pre-solved statements (generated in an accepted shape; credited in the file)."


def match(g):
    return store.has(g)


def fast(g):
    return True


def generate(g, out):
    return store.get(g, os.path.dirname(os.path.abspath(out))) or False
