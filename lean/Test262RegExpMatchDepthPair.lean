import Test262RegExpMatchDepthSize

/-! A pair literal is evaluated before the inline match or the access
through the saved dictionary. Preserve the reversed argument order of
the pinned compareArray helper's length and element checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (range Child child accessed)
open RegExpReferences (left Left left_done agrees Agrees agreement)
open RegExpPairKeys (property Property property_ok indices Indexed indexed)

inductive Target where
  | row (e : RegExpMeasured.Expr) (index : Nat)
  | named (e : RegExpMeasured.Expr) (key : Text)
  | saved (dictionary : ObjectId) (key : Text)

def locate (h : World) : Target → Option (ObjectId × World)
  | .row e n => do
    let (i,t) ← indices e h
    return (← child t i (Assign.indexKey n),t)
  | .named e k => do
    let (g,t) ← property h (.call e)
    return (← child t g (.string k),t)
  | .saved g k => do
    return (← child h g (.string k),h)

inductive Located (h : World) : Target → ObjectId → World → Prop where
  | row : Indexed e h i t → Child t i (Assign.indexKey n) j → Located h (.row e n) j t
  | named : Property h (.call e) g t → Child t g (.string k) j → Located h (.named e k) j t
  | saved : Child h g (.string k) j → Located h (.saved g k) j h

theorem located (ok : locate h q = some (i,t)) : Located h q i t := by
  cases q with
  | row =>
    obtain ⟨⟨_,_⟩,read,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,cell,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact .row (indexed read) (accessed cell)
  | named =>
    obtain ⟨⟨_,_⟩,read,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,cell,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact .named (property_ok read) (accessed cell)
  | saved =>
    obtain ⟨_,cell,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .saved (accessed cell)

def pair (h : World) (x y : Nat) (q : Target) : Option World := do
  let (i,u) ← left h (.literal (range x y))
  let (j,t) ← locate u q
  guard (agrees t j i)
  return t

def Pair (h : World) (x y : Nat) (q : Target) (t : World) :=
  ∃ i u j, Left h (.literal (range x y)) i u ∧ Located u q j t ∧ Agrees t j i

theorem paired (ok : pair h x y q = some t) : Pair h x y q t := by
  unfold pair at ok
  cases first : left h (.literal (range x y)) with
  | none => rw [first] at ok;cases ok
  | some z =>
    obtain ⟨i,u⟩ := z
    rw [first] at ok
    obtain ⟨_,eq,more⟩ := Assign.bind_some_iff.mp ok
    cases eq
    obtain ⟨⟨j,v⟩,second,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,compared,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact ⟨i,u,j,left_done first,located second,agreement (GeneratorMeta.guarded compared)⟩

end JsProof.Test262.RegExpMatchDepth
