import Test262RegExpExecOrderRead

/-! A block comment must end at the first terminator. Each interior
fragment has already rejected an embedded close. Statement cuts are
always physical newlines and cannot split a restricted production. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

def clean (rev : Program) : Bool → Program → Option Program
  | false,[] => some rev.reverse
  | false,.beginComment :: xs => clean rev true xs
  | true,.interior :: xs => clean rev true xs
  | true,.endComment :: xs => clean rev false xs
  | true,_ => none
  | false,.interior :: _ | false,.endComment :: _ => none
  | false,.trivia :: xs => clean rev false xs
  | false,x :: xs => clean (x :: rev) false xs

structure Plan where
  helper : Bool
  commands : List Command
  deriving Lean.ToExpr

def assemble (rev : List Command) : Program → Option (List Command)
  | [] => some rev.reverse
  | .execute c :: rest => assemble (c :: rev) rest
  | .beginTry :: .opening :: .signal pre n :: .failTry :: .closing ::
      .beginCatch :: .opening :: .caught want :: .closing :: rest =>
    assemble (.direct (.catches pre n want) :: rev) rest
  | .beforeNull s :: .afterNull :: rest => assemble (.direct (.miss s) :: rev) rest
  | .beforeCheck arg :: .cursor v :: .index n :: .input s :: .captures xs :: rest =>
    assemble (.inspect arg ⟨v,n,s,xs⟩ :: rev) rest
  | _ => none

def prelude : Program → Option Plan
  | .helper 0 :: .opening :: .helper 1 :: .helper 2 :: .helper 3 :: .helper 4 ::
    .helper 5 :: .helper 6 :: .helper 7 :: .helper 8 :: .helper 9 :: .helper 10 ::
    .helper 11 :: .helper 12 :: .closing :: .helper 13 :: .helper 14 :: rest => do
      return ⟨true,← assemble [] rest⟩
  | .helper 13 :: .helper 14 :: rest => do return ⟨false,← assemble [] rest⟩
  | _ => none

def produced (items : Program) := (clean [] false items).bind prelude

def valid (helper : Bool) : Bool → List Command → Bool
  | _,[] => true
  | initial,.reject _ :: cs => initial && valid helper initial cs
  | _,.inspect _ _ :: cs => helper && valid helper false cs
  | _,_ :: cs => valid helper false cs

def permitted (p : Plan) := !p.commands.isEmpty && valid p.helper true p.commands

def evaluate (p : Plan) := if permitted p then run first p.commands else none
def execute (items : Program) := (produced items).bind evaluate
def check (items : Program) := (execute items).isSome

def Verified (items : Program) : Prop :=
  Resolved initial header ∧
  ∃ p t, produced items = some p ∧ permitted p = true ∧ Runs first p.commands t

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases eq : execute items with
  | none => rw [eq] at ok;cases ok
  | some t =>
    obtain ⟨p,assembled,done⟩ := Assign.bind_some_iff.mp eq
    unfold evaluate at done
    split at done
    next yes => exact ⟨installed.1,p,t,assembled,yes,ran done⟩
    next => cases done

end JsProof.Test262.RegExpExecOrder
