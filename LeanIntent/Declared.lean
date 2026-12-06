module

public import LeanIntent.Declared.Handler
public meta import LeanIntent.Declared.Handler
public meta import Lean.Elab.Deriving.Basic

public section

namespace LeanIntent.Declared

open Lean Elab in
meta initialize registerDerivingHandler ``HasCode handler

end LeanIntent.Declared
