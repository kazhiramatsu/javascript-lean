import Test262TemporalConstructorInfinityRead

/-!
Calendar string positions and constructor arities are checked before using the fragment. For every accepted call, the first infinite conversion makes the remainder irrelevant to the access log. All the factories have already run.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}

def width : Family → Nat
  | .duration => 10
  | .date => 3
  | .dateTime => 9
  | .time => 6
  | .monthDay | .yearMonth => 4
  | _ => 0

def minimum : Family → Nat
  | .monthDay | .yearMonth => 2
  | .date | .dateTime => 3
  | _ => 1

def isoAt (f : Family) (i : Nat) := decide (f = .monthDay ∨ f = .yearMonth) && i == 2

def Scalar.exact : Scalar → Bool
  | .finite n => (Literal.integer n).safe
  | .inf _ => true

def placed (f : Family) (seen : Bool) : Nat → List Arg → Bool
  | _,[] => true
  | i,a::as =>
    let fits := match a with
      | .calendar => isoAt f i
      | .plain x => !seen && !(isoAt f i) && x.exact
      | .observer x _ => seen && !(isoAt f i) && x.exact
    fits && placed f seen (i+1) as

def shaped (f : Family) (seen : Bool) (args : List Arg) : Bool :=
  decide (minimum f ≤ args.length ∧ args.length ≤ width f) &&
    (!seen || decide (args.length = width f ∨ (f = .dateTime ∧ args.length = 3))) && placed f seen 0 args

def Arg.item : Arg → Option Scalar
  | .calendar => none
  | .plain x | .observer x _ => some x

def Arg.effects : Arg → Log
  | .observer _ name => [.read name,.call name]
  | _ => []

def labels (log : Log) := log.map fun event =>
  match event with
  | .read s => ascii "get " ++ s ++ ascii ".valueOf"
  | .call s => ascii "call " ++ s ++ ascii ".valueOf"

def untilError : List Arg → Option Log
  | [] => none
  | a::as =>
    match a.item with
    | some (.inf _) => some a.effects
    | _ => do return a.effects ++ (← untilError as)

inductive Prefix : List Arg → Log → Prop where
  | endAt {a tail sign} : a.item = some (.inf sign) → Prefix (a::tail) a.effects
  | prior {a tail log} : (∀ sign, a.item ≠ some (.inf sign)) → Prefix tail log →
      Prefix (a::tail) (a.effects ++ log)

theorem stops (hit : untilError xs = some es) : Prefix xs es := by
  induction xs generalizing es with
  | nil => cases hit
  | cons a as ih =>
    rw [untilError] at hit
    split at hit
    · cases hit
      exact .endAt (by assumption)
    · rename_i no
      obtain ⟨rest,later,hit⟩ := Assign.bind_some_iff.mp hit
      cases hit
      exact .prior (fun sign bad => no _ bad) (ih later)

theorem Prefix.cuts (h : Prefix xs es) :
    ∃ front a tail sign, xs = front ++ (a :: tail) ∧ a.item = some (.inf sign) ∧
      es = front.flatMap Arg.effects ++ a.effects ∧
      ∀ rest, untilError (front ++ a :: rest) = some es := by
  induction h with
  | endAt hit => exact ⟨[],_,_,_,rfl,hit,rfl,fun _ => by simp [untilError,hit]⟩
  | @prior a tail log before _ ih =>
    obtain ⟨front,x,_,_,same,hit,eq,cut⟩ := ih
    refine ⟨a::front,x,_,_,by rw [same,List.cons_append],hit,?_,?_⟩
    · simp [eq]
    · intro rest
      rw [List.cons_append,untilError]
      split
      · exact (before _ (by assumption)).elim
      · rw [cut]; rfl

end JsProof.Test262.TemporalConstructorInfinity
