import Test262StringLookaheadInvoke

/-! In addition to the Script's count assertion, require a reset
lastIndex and certify that every element is the empty String. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringLookahead
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpPatternSource (Source enter Entered entered library)
open RegExpStrictReset (Method fetch fetched FoundHook)
open Objects.RegExpContext (Rule)
open StringNormalArgument (method found)

def path (p : Program) (x : Frame) (i : ObjectId) : List Lookup :=
  [binding p.name (.object i),⟨i,key "length",number p.count⟩,
    ⟨x.id,RegExpExec.lastKey,number 0⟩]

def item (i : ObjectId) (k : Nat) : Lookup := ⟨i,Assign.indexKey k,text []⟩

def empty (h : World) (i : ObjectId) : Nat → Bool
  | 0 => true
  | k+1 => (item i k).check h && empty h i k

theorem elements (ok : empty h i n = true) : ∀ k, k < n → (item i k).Read h := by
  induction n with
  | zero => intro k lt;exact False.elim (Nat.not_lt_zero k lt)
  | succ n ih =>
    obtain ⟨this,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro k lt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
    | inl eq => subst k;exact Lookup.read this
    | inr less => exact ih rest k less

def run (p : Program) : Option World := do
  let (x,r,h) ← start p
  let (i,u) ← invoke p x r h
  let t ← place u p.name (.object i)
  guard (resolve t (path p x i) && empty t i p.count)
  return t

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ x r h i u t, Started p x r h ∧ Invoked p x r h i u ∧ Placed u p.name (.object i) t ∧
    Resolved t (path p x i) ∧ ∀ k, k < p.count → (item i k).Read t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨x,r,h⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,u⟩,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨v,e,f⟩ := Assign.bind_some_iff.mp d
    obtain ⟨_,g,_⟩ := Assign.bind_some_iff.mp f
    obtain ⟨observed,items⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded g)
    exact ⟨x,r,h,i,u,v,started a,invoked c,placed e,resolved observed,elements items⟩

end JsProof.Test262.StringLookahead
