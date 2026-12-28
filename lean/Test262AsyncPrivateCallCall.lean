import Test262AsyncPrivateCallStore

/-!
Both checks for ordinary visibility precede private member access. The inherited getter uses its actual receiver, and the arrow returning lexical this is evaluated on the same object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot lookup install)
open Classes.PrivateGenerator (Table dispatch)

def named (w : World) (fn : ObjectId) : Bool :=
  match w.heap.node fn with
  | none => false
  | some o => decide (o.own (key "name") = some
      (.data (.primitive (.text (units "#m"))) false false true))

def readPrivate (w : World) (obj : ObjectId) : Option ObjectId :=
  match privateGet w (w.address obj) with
  | .normal id => some id
  | _ => none

def readRef (w : World) (obj : ObjectId) : Option ObjectId := do
  let (.normal (.object f),_) ← inherited w obj | none
  pure f

def returnsThis (obj : ObjectId) := obj

def constructorChecks (w : World) (obj : ObjectId) : Option ObjectId := do
  guard (invisible w obj)
  let f ← readPrivate w obj
  -- The closure table is the witness of typeof "function".
  guard (w.shared = some f)
  let r ← readRef w obj
  guard (r = f)
  let same ← readPrivate w (returnsThis obj)
  guard (f = same)
  pure f

def outerChecks (w : World) (c other : ObjectId) : Option ObjectId := do
  guard (invisible w w.proto && invisible w w.owner && invisible w c)
  let first ← readRef w c
  let second ← readRef w other
  guard (first = second)
  guard (named w first)
  pure first

def fieldCall (w : World) (obj : ObjectId) : Option ObjectId := do
  let wrapper ← Classes.publicMethod w.heap obj "method"
  guard (wrapper = w.bridge)
  let fn ← readPrivate w obj
  guard (Classes.lookup (w.address obj) w.fields = some fn)
  pure fn

theorem guardTrue {p : Prop} [Decidable p] {v}
    (ok : (guard p : Option Unit) = some v) : p := by
  by_cases h : p
  · exact h
  · simp only [guard,h,ite_false] at ok
    cases ok

theorem hidden {w obj} (ok : invisible w obj = true) :
    (∃ o, w.heap.node obj = some o ∧ o.own (key "#m") = none) ∧
    Objects.search w.heap obj (key "#m") 2 = some none := by
  unfold invisible at ok
  cases own : w.heap.node obj with
  | none => rw [own] at ok; cases ok
  | some o =>
    rw [own] at ok
    dsimp only at ok
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp ok
    refine ⟨⟨o,rfl,?_⟩,?_⟩
    · cases found : o.own (key "#m") with
      | none => rfl
      | some => rw [found] at x; cases x
    · cases found : Objects.search w.heap obj (key "#m") 2 with
      | none => rw [found] at y; cases y
      | some item =>
        cases item with
        | none => rfl
        | some => rw [found] at y; cases y

theorem internal {w obj f} (ok : constructorChecks w obj = some f) :
    invisible w obj = true ∧ readPrivate w obj = some f ∧ w.shared = some f ∧
      readRef w obj = some f ∧ readPrivate w (returnsThis obj) = some f := by
  obtain ⟨_,vis,ok⟩ := splitBind ok
  obtain ⟨_,priv,ok⟩ := splitBind ok
  obtain ⟨_,closure,ok⟩ := splitBind ok
  obtain ⟨_,getter,ok⟩ := splitBind ok
  obtain ⟨_,same,ok⟩ := splitBind ok
  obtain ⟨_,again,ok⟩ := splitBind ok
  obtain ⟨_,equal,ok⟩ := splitBind ok
  cases ok
  exact ⟨guardTrue vis,priv,guardTrue closure,(guardTrue same) ▸ getter,(guardTrue equal).symm ▸ again⟩

theorem external {w c d f} (ok : outerChecks w c d = some f) :
    invisible w w.proto = true ∧ invisible w w.owner = true ∧ invisible w c = true ∧
    readRef w c = some f ∧ readRef w d = some f ∧ named w f = true := by
  obtain ⟨_,absent,ok⟩ := splitBind ok
  obtain ⟨_,left,ok⟩ := splitBind ok
  obtain ⟨_,right,ok⟩ := splitBind ok
  obtain ⟨_,eq,ok⟩ := splitBind ok
  obtain ⟨_,name,ok⟩ := splitBind ok
  cases ok
  have missed := guardTrue absent
  rw [Bool.and_eq_true,Bool.and_eq_true] at missed
  exact ⟨missed.1.1,missed.1.2,missed.2,left,(guardTrue eq).symm ▸ right,guardTrue name⟩

theorem field_identity {w obj f} (ok : fieldCall w obj = some f) :
    Classes.publicMethod w.heap obj "method" = some w.bridge ∧
    readPrivate w obj = some f ∧ Classes.lookup (w.address obj) w.fields = some f := by
  obtain ⟨_,bridge,ok⟩ := splitBind ok
  obtain ⟨_,eq,ok⟩ := splitBind ok
  obtain ⟨_,priv,ok⟩ := splitBind ok
  obtain ⟨_,slot,ok⟩ := splitBind ok
  cases ok
  exact ⟨(guardTrue eq) ▸ bridge,priv,guardTrue slot⟩

end JsProof.Test262.AsyncPrivateCall
