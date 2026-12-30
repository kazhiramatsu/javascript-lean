import Test262RegExpGlobalUpdateRead
import Test262RegExpCallbackBridge
import ObjectUpdate
import NumberPrecision

/-! Post-increment on either the captured RegExp's lastIndex or a
local counter. Both operands are exact nonnegative integers. The
primitive Number conversion, same-reference PutValue and saved old
result follow the common Update rules. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpReplaceCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpGlobalUpdate (Site Prepared prepare prepared)
open RegExpClosures (localVar write)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open StringScripts (getter)
set_option exponentiation.threshold 4096
open Update (Operation Actions Executes)
open RegExpMatchReject (put written)

def num (n : Nat) := Objects.Value.primitive (number n)

def add (x y : Number) : Option Number := do
  let .natural n := ArraySearch.truncate x | none
  if x = .ofNat n ∧ y = .ofNat 1 ∧ n < ArraySearch.limit then some (.ofNat (n+1)) else none

theorem exact_add (ok : add x y = some z) :
    ∃ n : Nat, x.finiteUnits = some (false,n*2^1074) ∧ y = .ofNat 1 ∧
      z.finiteUnits = some (false,(n+1)*2^1074) := by
  unfold add at ok
  split at ok
  next n _ =>
    split at ok
    next yes =>
      obtain ⟨rfl,rfl,lt⟩ := yes
      cases ok
      have bound : n+1 ≤ 2^53 := Nat.le_trans (show n+1 ≤ ArraySearch.limit from lt) (by decide)
      exact ⟨n,Number.natural_exact (Nat.le_of_succ_le bound),rfl,Number.natural_exact bound⟩
    next => cases ok
  next => cases ok

inductive Reference where
  | cursor (i : ObjectId)
  | variableName (name : String)

def load (h : World) (r : Reference) : Option (Objects.Value × World) :=
  match r with
  | .cursor i => StringMutation.read h i lastKey
  | .variableName name => do return (← localVar h name,h)

def store (h : World) (r : Reference) (v : Objects.Value) : Option World :=
  match r with
  | .cursor i => put h i lastKey v
  | .variableName name => some (write h name v)

def arith : Objects.Compound.Arithmetic State where
  conversion := StringScripts.conversion
  symbol := RegExpSteps.ops.strings.toPrimitive
  numeric
    | .primitive (.number n) => some (.normal (.primitive (.number n)))
    | _ => none
  compute := fun _ _ _ => none

def post : Operation := ⟨.inc,.after⟩

def actions (r : Reference) : Actions State Reference Reference where
  resolve h := some (.normal r,h)
  read h ref := do
    let (x,t) ← load h ref
    return (.normal (ref,x),t)
  arithmetic := arith
  sum := add
  write h ref v := do return (.normal (),← store h ref v)

def increment (r : Reference) (h : World) : Option (Datum × World) := do
  let (.normal (.primitive d),t) ← Update.run (actions r) post h | none
  return (d,t)

def Updated (r : Reference) (h : World) (d : Datum) (t : World) :=
  Executes (actions r) post h (.normal (.primitive d),t)

theorem updated (ok : increment r h = some (d,t)) : Updated r h d t := by
  obtain ⟨_,hit,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next => cases more; exact Update.run_iff.mp hit
  next => cases more

theorem same_reference (ok : Updated r h d t) :
    ∃ raw u v next, load h r = some (raw,u) ∧
      Objects.Compound.Converted arith .sub u raw (.normal (.primitive d),v) ∧
      Update.adjust add .inc (.primitive d) = some next ∧ store v r next = some t := by
  obtain ⟨a,x,b,y,raw,old,z,next,start,get,cast,adj,set,done⟩ := Update.normal_iff.mp ok
  cases start
  change old = .primitive d at done
  subst old
  obtain ⟨⟨val,u⟩,got,eq⟩ := Assign.bind_some_iff.mp get
  cases eq
  obtain ⟨w,put,eq⟩ := Assign.bind_some_iff.mp set
  cases eq
  exact ⟨_,_,z,next,got,cast,adj,put⟩

end JsProof.Test262.RegExpReplaceCounter
