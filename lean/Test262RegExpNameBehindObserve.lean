import Test262RegExpNameBehindNames

/-! assert.compareArray(a,b) evaluates a before b, then reads b.length
before a.length, loops on a.length, and reads b[i] before a[i]. The
literal first argument and the dynamic second argument share a heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNameBehind
open Objects
open RegExpDirections (Term)
open RegExpDirectionNames (Rule)
open RegExpNames (Names)
open Values (Text Datum)
open RegExpGroupView (factory elements)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpExecArguments (read Saw)
open StringScripts (World)
open Assign (lengthKey)
open RegExpShadow (namedValue looked_up ValueRead)

def produce (p : Literal) (s : Text) (keys : Bool) (h : World) :
    Option (ObjectId × World) :=
  if keys then names p s h else do
    let (.object i,t) ← call p s h .matching | none
    return (i,t)

inductive Produced (p : Literal) (s : Text) (h : World) : Bool → ObjectId → World → Prop where
  | keys : Named p s h i t → Produced p s h true i t
  | array : Called p s h .matching (.object i) t → Produced p s h false i t

theorem produced (ok : produce p s keys h = some (i,t)) : Produced p s h keys i t := by
  cases keys with
  | true => exact .keys (named ok)
  | false =>
    obtain ⟨⟨v,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases rest
    | object => cases rest;exact .array (called hit)

def arrays (p : Literal) (s : Text) (keys : Bool) (xs : List Datum) (h : World) :
    Option World := do
  let (a,u) ← Enumerate.create factory h (elements xs)
  let (b,t) ← produce p s keys u
  let pair : Pair := ⟨b,a⟩
  if xs.length ≤ Arrays.maxLength && compare t pair lengthKey &&
      read t a lengthKey (.number (.ofNat xs.length)) &&
      loop t pair 0 xs.length then
    return t
  none

def ComparedArrays (p : Literal) (s : Text) (keys : Bool) (xs : List Datum)
    (h t : World) :=
  ∃ a u b, Enumerate.Created factory h (elements xs) a u ∧ Produced p s u keys b t ∧
    Compared t ⟨b,a⟩ lengthKey ∧ Saw t a lengthKey (.number (.ofNat xs.length)) ∧
    Iterated t ⟨b,a⟩ xs.length 0

theorem compared (ok : arrays p s keys xs h = some t) :
    ComparedArrays p s keys xs h t := by
  obtain ⟨⟨a,u⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,v⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    cases done
    obtain ⟨pre,each⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨first,size⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨small,both⟩ := Bool.and_eq_true_iff.mp first
    have count := RegExpExecArguments.saw size
    exact ⟨a,u,b,Enumerate.created built,produced hit,RegExpArray.compared both,count,
      RegExpArray.iterated (of_decide_eq_true small) count (Nat.zero_add _) each⟩
  next => cases done

inductive Selection where
  | failed
  | field (k : Text) (value : Datum)
  deriving Lean.ToExpr, Repr

def examine (h : World) : Objects.Value → Selection → Bool
  | .primitive .null,.failed => true
  | .object i,.field k v => namedValue h i (.primitive v) (.named (.string k))
  | _,_ => false

inductive Examined (h : World) : Objects.Value → Selection → Prop where
  | failed : Examined h (.primitive .null) .failed
  | field : ValueRead h i (.primitive v) (.named (.string k)) →
      Examined h (.object i) (.field k v)

theorem examined (ok : examine h v sel = true) : Examined h v sel := by
  unfold examine at ok
  split at ok
  · exact .failed
  · exact .field (looked_up ok)
  · cases ok

end JsProof.Test262.RegExpNameBehind
