/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Glue types and composition in the universe (doc/cubical/DESIGN.md, Sect. 5).
*/
#pragma once
#include "kernel/environment.h"

namespace lean {
void initialize_cubical_glue();
void finalize_cubical_glue();
}
