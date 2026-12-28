import Test262Descriptor

/-! ECMA-262 2025 §14.7.5. Stable for-in enumeration on the descriptor
heap, with a local test and an unlabelled break. The loop variable is
the current string key when control leaves the loop. No key or getter
is visited by the body after a hit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFlow
open Objects (Key Heap)
open Values (Text)
open DescriptorScripts (Store V bindName boolean receiver keys)

structure Probe where
  cursor : String
  receiverName : String
  needle : Text
  flag : String
  deriving Lean.ToExpr, Repr

def assign (q : Probe) (s : Text) (h : Store) :=
  bindName h q.cursor (.primitive (.text s))

def found (q : Probe) (s : Text) (h : Store) :=
  bindName (assign q s h) q.flag (boolean true)

inductive Walk (q : Probe) : Store → List Key → Store → Prop where
  | done : Walk q h [] h
  | symbol : Walk q h tail t → Walk q h (.symbol i :: tail) t
  | next : (s == q.needle) = false → Walk q (assign q s h) tail t →
      Walk q h (.string s :: tail) t
  | leave : (s == q.needle) = true → Walk q h (.string s :: tail) (found q s h)

def walk (q : Probe) (h : Store) : List Key → Store
  | [] => h
  | .symbol _ :: tail => walk q h tail
  | .string s :: tail =>
    if s == q.needle then found q s h else walk q (assign q s h) tail

theorem walked (q : Probe) (h : Store) (names : List Key) : Walk q h names (walk q h names) := by
  induction names generalizing h with
  | nil => exact .done
  | cons k rest ih =>
    cases k with
    | symbol => exact .symbol (ih h)
    | string s =>
      rw [walk]
      cases hit : s == q.needle with
      | false => exact .next hit (ih _)
      | true => exact .leave hit

theorem walk_iff {q : Probe} {h t : Store} {ks : List Key} : walk q h ks = t ↔ Walk q h ks t := by
  constructor
  · rintro rfl
    exact walked q h ks
  · intro ran
    induction ran with
    | done => rfl
    | symbol _ ih => exact ih
    | next ne _ ih => rw [walk,ne];exact ih
    | leave hit => rw [walk,hit];rfl

theorem hit_stops (q : Probe) (h : Store) (tail : List Key)
    (hit : (s == q.needle) = true) :
    walk q h (.string s :: tail) = found q s h :=
  walk_iff.mpr (.leave hit)

theorem nodes_unchanged {q : Probe} {h t : Store} {ks : List Key}
    (ran : Walk q h ks t) : t.nodes = h.nodes := by
  induction ran with
  | done | leave => rfl
  | symbol _ ih | next _ _ ih => exact ih

def search (h : Store) (q : Probe) : Option Store := do
  let _ ← DescriptorScripts.lookup h q.flag
  let v ← DescriptorScripts.lookup h q.receiverName
  let i ← receiver h v
  let names ← keys h i [] h.nodes.length
  return walk q h names

def Searches (h : Store) (q : Probe) (t : Store) : Prop :=
  ∃ old v i ks, DescriptorScripts.lookup h q.flag = some old ∧
    DescriptorScripts.lookup h q.receiverName = some v ∧ receiver h v = some i ∧
    keys h i [] h.nodes.length = some ks ∧ Walk q h ks t

theorem search_iff {h t : Store} {q : Probe} : search h q = some t ↔ Searches h q t := by
  unfold search Searches
  constructor
  · intro ok
    obtain ⟨old,flag,second⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨v,base,third⟩ := Objects.Assign.bind_some_iff.mp second
    obtain ⟨i,identity,fourth⟩ := Objects.Assign.bind_some_iff.mp third
    obtain ⟨ks,names,done⟩ := Objects.Assign.bind_some_iff.mp fourth
    exact ⟨old,v,i,ks,flag,base,identity,names,walk_iff.mp (Option.some.inj done)⟩
  · rintro ⟨old,v,i,ks,flag,base,identity,names,ran⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,flag,Objects.Assign.bind_some_iff.mpr ⟨_,base,
      Objects.Assign.bind_some_iff.mpr ⟨_,identity,Objects.Assign.bind_some_iff.mpr
        ⟨_,names,congrArg some (walk_iff.mpr ran)⟩⟩⟩⟩

end JsProof.Test262.DescriptorFlow
