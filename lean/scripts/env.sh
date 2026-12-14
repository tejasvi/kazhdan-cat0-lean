#!/bin/bash
# Serialised `lake env lean FILE` (e.g. for #print axioms checks); same lock as build.sh.
# Passes the lakefile's leanOptions explicitly (lake env lean ignores them): autoImplicit=false, relaxedAutoImplicit=false,
# Elab.async=false.
cd "$(dirname "$0")/.."
exec flock /tmp/paper3_lean_build.lock nice -n 19 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false "$@"
