import Test262RegExpExecMatrixSetup

/-! Only the two readonly passes branch on global || sticky. Follow
the short-circuiting getter order, then resolve the error constructor
only for the assert.throws path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecMatrix
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (lockWith LockedWith lockedWith)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpClosures (localVar write read_back)
open RegExpCopy (Request Pair copied Cloned cloned)
open RegExpStrictReset (initial kind paths)
open RegExpCursor (Method)
open RegExpFlags (Flag)
open RegExpTemplate (text)

def flag (a : Pair) (h : World) (f : Flag) : Option (Bool × World) := do
  let (.normal (.primitive (.flag b)),t) ← StringFlags.read a.final.scope h a.j f.key | none
  return (b,t)

def FlagRead (a : Pair) (h : World) (f : Flag) (b : Bool) (t : World) :=
  RegExpFlags.Accessed (StringFlags.getter a.final.scope) StringFlags.accessor 3
    h a.j f.key (.normal (.primitive (.flag b)),t)

theorem flag_read (ok : flag a h f = some (b,t)) : FlagRead a h f b t := by
  obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next => cases tail; exact RegExpFlags.access_iff.mp hit
  next => cases tail

def disjunction (a : Pair) (h : World) : Option (Bool × World) := do
  let (b,t) ← flag a h .global
  if b then some (true,t) else flag a t .sticky

inductive Disjunction (a : Pair) (h : World) : Bool → World → Prop where
  | left : FlagRead a h .global true t → Disjunction a h true t
  | right : FlagRead a h .global false u → FlagRead a u .sticky b t →
      Disjunction a h b t

theorem short_circuit (ok : disjunction a h = some (b,t)) : Disjunction a h b t := by
  obtain ⟨⟨c,u⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | false => exact .right (flag_read hit) (flag_read tail)
  | true => cases tail; exact .left (flag_read hit)

def branch (a : Pair) (h : World) : Mode → Option (Bool × World)
  | .basic => some (false,h)
  | _ => disjunction a h

def Branch (a : Pair) (h : World) (m : Mode) (b : Bool) (u : World) :=
  match m with
  | .basic => b = false ∧ u = h
  | _ => Disjunction a h b u

theorem taken (ok : branch a h m = some (b,t)) : Branch a h m b t := by
  cases m with
  | basic => cases ok; exact ⟨rfl,rfl⟩
  | fixed | changing => exact short_circuit ok

end JsProof.Test262.RegExpExecMatrix
