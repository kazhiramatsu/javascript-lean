import JSourceValues

/-! The semantics does not expose string_of_native_error as a standalone
operator. JsInit.v:553 instead uses it to create the name of each error
prototype. Check the resulting own data property in the existing state. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Objects

def nativePlace (ne : Native) := placement (.prealloc_native_error_proto ne)

def nativeName (s : T) (ne : Native) : Option Descriptor :=
  match (getObj s (loc (nativePlace ne).1)).atN 0 with
  | .obj o => o.own (.string [110,97,109,101])
  | _ => none

theorem nativeReady (ne : Native) :
    pre (nativePlace ne).2 = loc (nativePlace ne).1 := by
  unfold nativePlace
  rw [preallocLookup]
  exact ite_eq_left (by cases ne <;> decide)

theorem nativeInitialized (ne : Native) :
    nativeName initial ne = some (.data (.primitive (.text (widen (string_of_native_error ne))))
                                   true false true) := by
  cases ne <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.nativeReady
#print axioms JsProof.JSCert.Source.nativeInitialized
