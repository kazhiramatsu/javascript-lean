import Test262FunctionNameEditsDescriptor
import ObjectErrorRealm
import ObjectEffects

/-! The strict callback and the non-strict expression issue the same [[Set]], and diverge in PutValue. The caught TypeError belongs to the active realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open FunctionSurface (call read write putValue)
open ErrorRealm (Catch Fault)
open Test262.Properties (same same_iff)

def typeFailure : Fault := ⟨.caller,.typeError⟩
def value (s : Text) := Objects.Value.primitive (.text s)

def attempt (strict : Bool) (s : Store) (i : ObjectId) (x : Text) : Option Unit := do
  let (b,_) ← write s i infoName (value x)
  match strict,putValue strict (value x) b with
  | true,.typeError => some ()
  | false,.normal _ => guard (!b)
  | _,_ => none

def Attempt (strict : Bool) (s : Store) (i : ObjectId) (x : Text) :=
  Set call s i infoName (value x) (.object i) 4 (.normal false,s) ∧
  if strict then
    putValue true (value x) false = .typeError ∧ Catch typeFailure typeFailure
  else putValue false (value x) false = .normal (value x)

theorem attempted {strict s i x u} (ok : attempt strict s i x = some u) :
    Attempt strict s i x := by
  obtain ⟨⟨b,m⟩,effect,r⟩ := Assign.bind_some_iff.mp ok
  cases b with
  | true => cases strict <;> cases r
  | false =>
    have done := FunctionSurface.written effect
    have eq := done.reject_preserves
    cases eq
    cases strict
    · exact ⟨done,rfl⟩
    · exact ⟨done,rfl,ErrorRealm.caught_iff.mpr rfl⟩

def reads (s : Store) (i : ObjectId) (x : V) : Option Unit := do
  let got ← read s i infoName
  guard (same got x)

def Reads (s : Store) (i : ObjectId) (x : V) :=
  Get call s i infoName (.object i) 4 (.normal x,s)

theorem seen {s i x u} (ok : reads s i x = some u) : Reads s i x := by
  obtain ⟨v,got,r⟩ := Assign.bind_some_iff.mp ok
  rw [(same_iff _ _).mp (guarded r)] at got
  exact FunctionSurface.read_get got

def install (s : Store) (i : ObjectId) (x : Text) (expected : V) : Option Store := do
  let t ← FunctionSurface.define 0 s i infoName (value x)
  let _ ← reads t i expected
  return t

def Installed (s : Store) (i : ObjectId) (x : Text) (expected : V) (t : Store) : Prop :=
  let (id,g) := s.allocate (FunctionSurface.attributes 0 (value x) none)
  Reads t i expected ∧
  ∃ d r before after, Objects.Properties.toDescriptor FunctionSurface.hooks g 4 (.object id) =
      some (.normal d,r) ∧ d.valid = true ∧ r.node i = some before ∧
      Objects.Properties.Applied before infoName d after ∧ t.node i = some after ∧
      t = r.setNode i after

theorem installed {s i x expected t} (ok : install s i x expected = some t) :
    Installed s i x expected t := by
  obtain ⟨t',change,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,r⟩ := Assign.bind_some_iff.mp r
  cases r
  exact ⟨seen got,FunctionSurface.defined change⟩

end JsProof.Test262.FunctionNameEdits
