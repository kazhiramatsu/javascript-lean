import Test262SuperBridge

/-! Source-level equivalence includes the constructor trace and final
binding for every allocation identity, as well as all parent assertions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SuperScripts
open Values

def Successful : Profile → Statement → Prop
  | .items,.items env slots goal => ItemsPass env slots goal
  | .record p,.record env entries body bump expected =>
    RecordPass p env entries body bump expected
  | _,_ => False

def Completes (profile : Profile) : List Statement → Prop
  | [s] => Successful profile s
  | _ => False

theorem completes_iff (profile : Profile) (ss : List Statement) :
    check profile ss = true ↔ Completes profile ss := by
  match ss with
  | [] => exact ⟨fun no => (by cases no),fun no => by cases no⟩
  | first :: _ :: _ => cases first <;> exact ⟨fun no => (by cases no),fun no => by cases no⟩
  | [s] =>
    cases profile <;> cases s
    · exact items_iff _ _ _
    · exact ⟨fun no => (by cases no),fun no => by cases no⟩
    · exact ⟨fun no => (by cases no),fun no => by cases no⟩
    · exact record_iff _ _ _ _ _ _

theorem profile_unique {p q : Profile} {ss : List Statement}
    (first : Completes p ss) (second : Completes q ss) : p = q := by
  match ss with
  | [] | _ :: _ :: _ => cases first
  | [s] =>
    cases p <;> cases q <;> cases s
    · rfl
    · rfl
    · cases second
    · cases first
    · cases first
    · cases second
    · cases first
    · exact congrArg Profile.record (CopyScripts.helpers_unique first.1 second.1)

def Pass (profile : Profile) (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith (lexAll profile) strictMode effective ts ∧ parse profile ts = some ss ∧
    ss ≠ [] ∧ Completes profile ss

theorem pass {profile : Profile} {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll profile body = .ok ts) (parsed : parse profile ts = some ss)
    (nonempty : ss ≠ []) (ok : check profile ss = true) (strictMode : Bool) :
    Pass profile strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith (lexAll profile) bind comment tokens strictMode,parsed,nonempty,
    (completes_iff profile ss).mp ok⟩

end JsProof.Test262.SuperScripts
