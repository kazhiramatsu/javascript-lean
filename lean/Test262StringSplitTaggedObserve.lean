import Test262StringSplitTaggedCall

/-! Materialize a fresh dense array and check its inherited
constructor, its length and its first element. Optional substring
runs on that same element through the ordinary String library. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitTagged
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)


inductive View where
  | original
  | part (first last : Nat)
  deriving Lean.ToExpr

def num (k : Nat) := Objects.Value.primitive (.number (.ofNat k))
def text (s : Text) := Objects.Value.primitive (.text s)

def inspect (h : World) (s want : Text) : View → Bool
  | .original => decide (s = want)
  | .part a b =>
    match StringCalls.lookup h (text s) substring with
    | some (.normal f,t) =>
      if f = substring.value then
        match (substring.plan (text s) [num a,num b]).run StringCalls.ops t with
        | some tr => decide (tr.result = .normal (.text want))
        | none => false
      else false
    | _ => false

inductive Inspected (h : World) (s want : Text) : View → Prop where
  | value : s = want → Inspected h s want .original
  | part : StringCalls.Lookup h substring (text s) t →
      Strings.Executes StringCalls.ops t (substring.plan (text s) [num a,num b])
        ⟨.normal (.text want),u,es⟩ → Inspected h s want (.part a b)

theorem inspected (ok : inspect h s want view = true) : Inspected h s want view := by
  cases view with
  | original => exact .value (of_decide_eq_true ok)
  | part a b =>
    rw [inspect] at ok
    split at ok
    next f t read =>
      split at ok
      next found =>
        subst f
        split at ok
        next tr ran =>
          obtain ⟨c,u,es⟩ := tr
          have eq : c = .normal (.text want) := of_decide_eq_true ok
          subst c
          exact .part (StringCalls.looked read) (Strings.run_iff.mp ran)
        next => cases ok
      next => cases ok
    next => cases ok

def references (i : ObjectId) (n : Nat) (s : Text) : List RegExpMatch.Lookup :=
  [builtinArray,⟨i,Assign.lengthKey,num n⟩,⟨i,Assign.indexKey 0,text s⟩]

def observe (s : Text) (h : World) (n : Nat) (view : View) (want : Text) : Bool :=
  match StringSplit.create h [s] with
  | none => false
  | some (i,t) => RegExpMatch.resolve t (references i n s) && inspect t s want view

def Observed (s : Text) (h : World) (n : Nat) (view : View) (want : Text) :=
  ∃ i t, StringSplit.Created h [s] i t ∧ RegExpMatch.Resolved t (references i n s) ∧
    Inspected t s want view

theorem observed (ok : observe s h n view want = true) : Observed s h n view want := by
  unfold observe at ok
  split at ok
  next => cases ok
  next i t made =>
    rw [Bool.and_eq_true] at ok
    exact ⟨i,t,StringSplit.created made,RegExpMatch.resolved ok.1,inspected ok.2⟩

end JsProof.Test262.StringSplitTagged
