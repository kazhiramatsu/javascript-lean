import JSourceCallReaderRecords

/-! Concrete source strings. The outer function returns its first
argument. Its ignored second argument is also a call. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (produce reset keep)

def omitted := "(function(x){'use strict';return x;})()"
def pass := "(function(x){\"use strict\";return x;})(this)"
def alternative := " ( function ( x ) {\n'use strict';\nx = false;\nreturn x; } ) ( this ) "
def equivalent := "(function(x){\"use strict\";x=false;return x;})(this)"

def many :=
  "(function(x){ 'use strict'; return x; })(\n" ++
  "  (function(x){ 'use strict'; x = true; return x; })(),\n" ++
  "  (function(x){ \"use strict\"; for(;x;x=false){ continue; } return x; })(this)\n" ++
  ")"

def examples : Code := .call keep [.call produce [],.call reset [.input]]

theorem here : read "this" = some .input := by kernel_rfl

theorem missing : read omitted = some (.call keep []) := by kernel_rfl

theorem sent : read pass = some (.call keep [.input]) := by kernel_rfl

def falsity : Pipe.Package :=
  ⟨Param.constantFalse,[.write false],by kernel_rfl⟩

theorem accepted_variant : read alternative = some (.call falsity [.input]) := by kernel_rfl

theorem identical : read alternative = read equivalent :=
  layout (by kernel_rfl)

theorem nested : read many = some examples := by kernel_rfl

theorem silent_loop :
    (read "(function(x){'use strict';for (; x; x = false) {} return x;})(this)").map
      surface = some (.call [.reset false] [.input]) := by kernel_rfl

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.here
#print axioms JsProof.JSCert.Source.CallReader.missing
#print axioms JsProof.JSCert.Source.CallReader.sent
#print axioms JsProof.JSCert.Source.CallReader.accepted_variant
#print axioms JsProof.JSCert.Source.CallReader.identical
#print axioms JsProof.JSCert.Source.CallReader.nested
#print axioms JsProof.JSCert.Source.CallReader.silent_loop
