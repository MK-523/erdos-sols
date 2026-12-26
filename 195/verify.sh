#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean -j2 Thin.lean
