import Test262RegExpLiveCursorReplace

/-! Resolve the Symbol property and the corresponding inherited
method on the captured variable. Each call includes both its
ordinary outer semantics and a witness to the reentrant inner exec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpCore (AnswerId)
open RegExpReload (Ran)

inductive Method where
  | matches
  | replace (replacement : Text)
  deriving Lean.ToExpr

def Method.kind : Method → RegExpProtocol.Kind
  | .matches => .matches
  | .replace _ => .replace

def path (x : Hook) (k : Method) :=
  RegExpBirth.lookup x.name x.id :: k.kind.path x.id

def answer (x : Hook) (p : Parsed) (m : Machine) (s : Text) (v : AnswerId) (t : World) :
    Method → Option (Outcome State Objects.Value)
  | .matches => some (.normal (RegExpUnit.external v),t)
  | .replace r => if Strings.allowed r then render x p m s r v t else none

def execute (x : Hook) (m : Machine) (s : Text) (k : Method) :
    Option (Outcome State Objects.Value) := do
  let p ← m.slots x.id
  if resolve m.heap (path x k) && available x p m s then
    let (.normal v,t) ← RegExpReload.run (engine x p) m x.id s | none
    answer x p m s v t k
  else none

def Applied (x : Hook) (p : Parsed) (m : Machine) (s : Text)
    (k : Method) (out : Outcome State Objects.Value) :=
  match k with
  | .matches => Objects.RegExpMatches.Executed (library x p m) m.heap (.object x.id) (text s) out
  | .replace r => RegExpSubstitution.Applied (library x p m) m.heap (.object x.id)
      (text s) (text r) out

theorem applied (prior : Ready x p m s) (ran : Ran (engine x p) m x.id s (.normal v,t))
    (done : answer x p m s v t k = some out) : Applied x p m s k out := by
  cases k with
  | «matches» => cases done; exact matched prior ran
  | replace =>
    rw [answer] at done
    split at done
    next yes => exact replaced prior ran (Strings.allowed_iff.mp yes) done
    next => cases done

def Executed (x : Hook) (m : Machine) (s : Text) (k : Method)
    (out : Outcome State Objects.Value) :=
  Resolved m.heap (path x k) ∧
  ∃ p v t, Ready x p m s ∧ Ran (engine x p) m x.id s (.normal v,t) ∧
    Applied x p m s k out

theorem executed (ok : execute x m s k = some out) : Executed x m s k out := by
  unfold execute at ok
  obtain ⟨p,slot,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next yes =>
    obtain ⟨seen,b⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp tail
    split at done
    next =>
      have prior := ready slot b
      have ran := RegExpReload.run_iff.mp hit
      exact ⟨resolved seen,p,_,_,prior,ran,applied prior ran done⟩
    next => cases done
  next => cases tail

end JsProof.Test262.RegExpLiveCursor
