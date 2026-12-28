import Test262CallbackOrderPost

/-!
Observe the actual receiver after writing the sorted values, then allocate the right-hand literal and call its inherited method on the resulting heap. Equality is on UTF-16 output, not on the two object references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

abbrev dispatch := JoinScripts.dispatch (JoinScripts.convert NumberText.render)
def toText (h : Realm) (i : ObjectId) : Option (Text × Realm) := do
  let (.normal (.object f),t) ← SearchEffects.getProperty h i JoinScripts.Method.stringify.key
    | none
  guard (f = JoinScripts.Method.stringify.slot)
  let (.normal (.primitive (.text v)),u) ← ArrayJoin.stringify dispatch t (.object i) | none
  pure (v,u)

theorem rendered {h i text u} (ok : toText h i = some (text,u)) :
    ∃ t, Get SearchEffects.total h i JoinScripts.Method.stringify.key (.object i)
      h.nodes.length (.normal (.object JoinScripts.Method.stringify.slot),t) ∧
      ArrayJoin.Stringifies dispatch t (.object i) (.normal (.primitive (.text text)),u) := by
  obtain ⟨⟨a,t⟩,got,ok⟩ := unpack ok
  cases a with
  | typeError | throwValue => cases ok
  | normal x =>
  cases x with
  | primitive | symbol => cases ok
  | object f =>
  obtain ⟨_,eq,stage⟩ := unpack ok
  cases (ScopeEval.allowed eq).symm
  obtain ⟨⟨b,final⟩,method,ok⟩ := unpack stage
  cases b with
  | typeError | throwValue => cases ok
  | normal y =>
  cases y with
  | object | symbol => cases ok
  | primitive datum =>
  cases datum <;> cases ok
  exact ⟨_,SearchEffects.get_sound got,ArrayJoin.stringify_iff.mp method⟩

structure Program where
  input : List Nat
  expected : List Nat
  deriving Lean.ToExpr

def assess (p : Program) : Option Unit := do
  let s ← setup p.input
  let u ← mutate s p.input p.expected
  guard (stored u s.array p.expected)
  let (left,t) ← toText u s.array
  let (j,w) ← literal t p.expected
  let (right,_) ← toText w j
  guard (left = right)

def check (p : Program) := (assess p).isSome

def Observed (p : Program) : Prop :=
  ∃ s u text t j w finalState, setup p.input = some s ∧
    Wrote s p.input p.expected u ∧ stored u s.array p.expected = true ∧ toText u s.array = some (text,t) ∧
    literal t p.expected = some (j,w) ∧ toText w j = some (text,finalState)

theorem check_iff {p} : check p = true ↔ Observed p := by
  have accepted : check p = true ↔ assess p = some () := by
    unfold check
    cases assess p <;> constructor <;> intro h <;> cases h <;> rfl
  rw [accepted]
  constructor
  · intro ok
    obtain ⟨s,start,ok⟩ := unpack ok
    obtain ⟨u,writes,ok⟩ := unpack ok
    obtain ⟨_,kept,ok⟩ := unpack ok
    obtain ⟨⟨text,t⟩,left,ok⟩ := unpack ok
    obtain ⟨⟨j,w⟩,array,ok⟩ := unpack ok
    obtain ⟨⟨other,finalState⟩,right,eq⟩ := unpack ok
    cases ScopeEval.allowed eq
    exact ⟨s,u,text,t,j,w,finalState,start,mutate_iff.mp writes,ScopeEval.allowed kept,left,array,right⟩
  · rintro ⟨s,u,text,t,j,w,last,start,writes,kept,left,array,right⟩
    exact repack start (repack (mutate_iff.mpr writes)
      (repack (ite_eq_left kept) (repack left (repack array (repack right (ite_eq_left rfl))))))

end JsProof.Test262.CallbackOrder
