import Test262FunctionAccessLookup
import Test262AnnexConflictArgument
import Test262LexicalDynamicBody

/-!
Small executable observations for strict functions, strict dynamic bodies, bound wrappers and constructed objects. Inspection reads descriptors without invoking the inherited getter. A TypeError assertion requires the actual abrupt completion. Unsupported operations fail outside the completion domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)

open Values (Text)

inductive Mode where
  | both | sloppy | strict
  deriving Lean.ToExpr

def Mode.includes : Mode → Bool → Bool
  | .both,_ => true
  | .sloppy,b => !b
  | .strict,b => b

inductive Origin where
  | declaration
  | inherited
  | callback
  | dynamic (construct : Bool) (text : Text)
  deriving Lean.ToExpr

def Origin.display : Origin → String
  | .dynamic .. => "anonymous"
  | .inherited => "_13_2_19_b_3_gs"
  | _ => "foo"

def Origin.subject (o : Origin) := Subject.ordinary o.display

def Origin.needsStrict : Origin → Bool
  | .inherited | .callback => true
  | _ => false

inductive Test where
  | read
  | write (value : Nat)
  | enumerate (inCall : Bool)
  deriving Lean.ToExpr

inductive Query where
  | descriptor | own | chain
  deriving Lean.ToExpr

inductive Program where
  | exercise (o : Origin) (k : Field) (t : Test)
  | inspect (k : Field) (q : Query)
  | newReceiver (k : Field) (input expected : Nat)
  | bind
  deriving Lean.ToExpr

def Program.needsStrict : Program → Bool
  | .exercise o .. => o.needsStrict
  | .inspect .. => true
  | _ => false

def Program.subject : Program → Subject
  | .exercise o .. => o.subject
  | .inspect .. => .ordinary ""
  | .newReceiver .. => .ordinary "foo"
  | .bind => .bound

def admits : Mode → Program → Bool
  | .both,p | .sloppy,p => !p.needsStrict
  | .strict,p => p.needsStrict

theorem safe_mode {m p strict} (ok : admits m p = true) (run : m.includes strict = true) :
    p.needsStrict = true → strict = true := by
  intro needs
  cases m with
  | strict => exact run
  | both | sloppy => rw [admits,needs] at ok; cases ok

def readThrows (h : Store) (k : Field) : Option Store := do
  let (.typeError,t) ← Objects.get invoke h 6 (property k) receiver 2 | none
  pure t

def writeThrows (h : Store) (k : Field) (v : V) : Option Store := do
  let (.typeError,t) ← Objects.set invoke h 6 (property k) v receiver 2 | none
  pure t

def query (h : Store) (k : Field) (q : Query) : Option V := do
  let o ← h.node 6
  match q with
  | .descriptor =>
    let none := o.own (property k) | none
    pure .undef
  | .own => pure (flag (o.own (property k)).isSome)
  | .chain => pure (flag (← Objects.search h 6 (property k) 2).isSome)

/-- A strict Function.prototype.call with the callee itself as the
explicit thisArg leaves it unchanged. On the direct loop path the
var tempIndex belongs to the Script. In both cases an empty for-in
trace entails zero assertions and no variable assignment. -/
def enumerate (h : Store) (obj : V) : Option Store := do
  let .object i := obj | none
  let ([],t) ← Objects.ForIn.run Objects.ForIn.still 12 h (Objects.ForIn.start i) | none
  pure t

def exercise (h : Store) (k : Field) : Test → Option Store
  | .read => readThrows h k
  | .write n => writeThrows h k (num n)
  | .enumerate inCall =>
    let target := if inCall then bindThis receiver else receiver
    enumerate h target
where
  bindThis (arg : V) := arg

def testBound (h : Store) : Option Store := do
  guard ((← query h .caller .own) = flag false)
  guard ((← query h .arguments .own) = flag false)
  let t ← readThrows h .caller
  let u ← writeThrows t .caller (.object 10)
  let v ← readThrows u .arguments
  writeThrows v .arguments (.object 11)

def construct (h : Store) (k : Field) (value : V) : Option (V × Store) := do
  let (.normal (.object proto),s) ← Objects.get invoke h 6 (key "prototype") receiver 1 | none
  let obj ← s.node 8
  guard (obj.prototype = some proto)
  let (.normal true,t) ← Objects.set invoke s 8 (property k) value (.object 8) 3 | none
  let (.normal x,u) ← Objects.get invoke t 8 (property k) (.object 8) 1 | none
  pure (x,u)

def execute (a : Layout) (p : Program) : Option (V × Store) := do
  let h := realm a p.subject
  match p with
  | .exercise _ k t => pure (.undef,← exercise h k t)
  | .inspect k q => pure (← query h k q,h)
  | .newReceiver k n e =>
    let (x,t) ← construct h k (num n)
    guard (Properties.same x (num e))
    pure (.undef,t)
  | .bind => pure (.undef,← testBound h)

end JsProof.Test262.FunctionAccess
