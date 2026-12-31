import Test262FunctionNameEditsSyntax

/-! The descriptor is captured after evaluating the target expression. Individual descriptor fields are ordinary reads. All observations use SameValue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open FunctionSurface (read call)
open Test262.Properties (same same_iff)

def examine (s : Store) (q : Query) : Option Store := do
  let (i,m) ← evaluate s q.source
  let (j,t) ← FunctionStorage.capture m i infoName
  let x ← read t j q.field.toKey
  guard (same x q.expected.val)
  return t

def Examined (s : Store) (q : Query) (t : Store) :=
  ∃ i m j, Loaded s q.source i m ∧ FunctionStorage.Captured m i infoName j t ∧
    Get call t j q.field.toKey (.object j) 4 (.normal q.expected.val,t)

theorem examined {s q t} (ok : examine s q = some t) : Examined s q t := by
  obtain ⟨⟨i,m⟩,r,e⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,cap,e⟩ := Assign.bind_some_iff.mp e
  obtain ⟨v,got,e⟩ := Assign.bind_some_iff.mp e
  obtain ⟨_,same,r'⟩ := Assign.bind_some_iff.mp e
  cases r'
  rw [(same_iff _ _).mp (guarded same)] at got
  exact ⟨i,m,j,loaded r,FunctionStorage.captured cap,FunctionSurface.read_get got⟩

def snapshot : List Query → Store → Option Store
  | [],s => some s
  | q::qs,s => do snapshot qs (← examine s q)

inductive Snapshots : List Query → Store → Store → Prop where
  | nil : Snapshots [] s s
  | cons : Examined s q m → Snapshots qs m t → Snapshots (q::qs) s t

theorem snapshots {qs s t} (ok : snapshot qs s = some t) : Snapshots qs s t := by
  induction qs generalizing s with
  | nil => cases ok;exact .nil
  | cons q qs ih =>
    obtain ⟨_,got,r⟩ := Assign.bind_some_iff.mp ok
    exact .cons (examined got) (ih r)

end JsProof.Test262.FunctionNameEdits
