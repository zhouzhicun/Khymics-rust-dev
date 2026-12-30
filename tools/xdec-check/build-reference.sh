#!/usr/bin/env bash
# Adapted from Khymics/tests/XdecArm64/build-reference.sh.
# Optional, local-only test build. All build products stay under the second argument.
set -euo pipefail
if [[ $# -ne 2 || ! -f "$1/include/xdec/spec/engine.h" || ! -f "$1/specs/arm64.xspec" ]]; then
    echo "Usage: build-reference.sh <xdec-source-directory> <temporary-build-directory>" >&2
    exit 2
fi
XDEC_ROOT=$(cd "$1" && pwd -P)
DRIVER_ROOT=$(cd "$(dirname "$0")" && pwd -P)
export XDEC_ROOT DRIVER_ROOT
export CXX="${CXX:-clang++}"
mkdir -p "$2"

# macOS ships GNU make and clang++. Use generated header dependencies so a driver
# change recompiles just reference.cpp. No CMake install or xdec CLI is needed.
make -C "$2" -j6 -f - reference <<'MAKE'
.DELETE_ON_ERROR:
empty :=
space := $(empty) $(empty)
source := $(subst $(space),\$(space),$(XDEC_ROOT))
driver := $(subst $(space),\$(space),$(DRIVER_ROOT))
compile := "$(CXX)" -std=c++20 -O2 -DNDEBUG -pthread -MMD -MP -I"$(XDEC_ROOT)/include" -I"$(XDEC_ROOT)/src/spec"

# Only the single-instruction spec engine, IL interpreter and library dependencies.
spec := ast check check_builtins check_expr check_stmt compile encoding engine lexer parser program symint
il := ceval expr function interp maturity op register_file type
support := arena compiler diag target
obs := clock context field job log metrics monitor process recorder sinks span threads
objects := obj/reference.o $(foreach group,spec il support obs,$(addprefix obj/$(group)/,$(addsuffix .o,$($(group)))))

reference: $(objects)
	"$(CXX)" -std=c++20 -pthread $^ -o "$@"

obj/reference.o: $(driver)/reference.cpp $(driver)/build-reference.sh
	@mkdir -p "$(@D)"
	$(compile) -c "$<" -o "$@"

obj/%.o: $(source)/src/%.cpp $(driver)/build-reference.sh
	@mkdir -p "$(@D)"
	$(compile) -c "$<" -o "$@"

-include $(objects:.o=.d)
MAKE
