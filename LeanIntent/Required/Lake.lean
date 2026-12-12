module

public import Lake.Config.Package

public section

namespace LeanIntent.Required

@[expose] def lakePackageId (pkg : _root_.Lake.Package) : Option Lean.PkgId :=
  pkg.id?

end LeanIntent.Required
