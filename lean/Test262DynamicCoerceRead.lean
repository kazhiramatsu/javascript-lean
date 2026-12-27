import Test262DynamicCoerceConvert
import Test262DynamicReuseRead

/-!
The complete Script declares and submits a single async function. Both lexical declarations are awaited before the four comparisons, each against the actual source literal. The enclosing function and its local variables cannot shadow the harness or conversion intrinsics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open JsProof.Test262.Runtime (Tokens)
open Objects.Conversion (Hint)
open ModuleAsync.Read (take sameLine)
open Objects.Assign (bind_some_iff)

structure Program where
  firstPath : Text
  secondPath : Text
  left : Expected
  right : Expected
  deriving Repr

def binder (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← ModuleAsync.Read.name ts
  guard (x != "asyncTest" && x != "await" && x != "arguments" && x != "eval")
  return (x,t)

def request (ts : Tokens) : Option (String × Text × Tokens) := do
  let (x,t) ← binder (← take [.word "const"] ts)
  let (path,t) ← DynamicReuse.Read.literal (← take [.eq,.word "await"] t)
  return (x,path,← take [.semi] t)

def coercion : Hint → String
  | .string => "String"
  | .number => "Number"

def comparison (x : String) (hint : Hint) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word (coercion hint),.lp,
    .word x,.rp,.comma] ts
  let (d,t) ← ModuleLive.Parse.literal t
  return (d,← DynamicReuse.Read.message t)

def assertions (x : String) (hint : Hint) (ts : Tokens) : Option (Expected × Tokens) := do
  let (a,t) ← comparison x hint ts
  let (b,t) ← comparison x (other hint) t
  return (⟨a,b⟩,t)

def header (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.word "async"] ts
  guard (sameLine t)
  let (fn,t) ← binder (← take [.word "function"] t)
  return (fn,← take [.lp,.rp,.lc] t)

def parse (ts : Tokens) : Option Program := do
  let (fn,t) ← header ts
  let (a,path,t) ← request t
  let (b,otherPath,t) ← request t
  guard (a != b && a != fn && b != fn)
  let (left,t) ← assertions a .string t
  let (right,t) ← assertions b .number t
  let [] ← take [.rc,.word "asyncTest",.lp,.word fn,.rp,.semi] t | none
  return ⟨path,otherPath,left,right⟩

def script (strict : Bool) (text : String) := Runtime.tokenize strict text >>= parse

structure Caller (strict : Bool) (text : String) (p : Program) : Prop where
  source : script strict text = some p
  calls : ∃ fn a b ts t u v w z,
    Runtime.Lex.Scanned true true (bytes text) ts ∧
    header ts = some (fn,t) ∧
    request t = some (a,p.firstPath,u) ∧ request u = some (b,p.secondPath,v) ∧
    (a != b && a != fn && b != fn) = true ∧
    assertions a .string v = some (p.left,w) ∧ assertions b .number w = some (p.right,z) ∧
    take [.rc,.word "asyncTest",.lp,.word fn,.rp,.semi] z = some []

theorem both {text p} (ok : script false text = some p) (strict : Bool) :
    Caller strict text p := by
  obtain ⟨ts,raw,steps⟩ := bind_some_iff.mp ok
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict text).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,source,steps⟩,?_⟩
  unfold parse at steps
  obtain ⟨⟨fn,t⟩,beginning,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨a,x,u⟩,one,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨b,y,v⟩,two,steps⟩ := bind_some_iff.mp steps
  obtain ⟨_,names,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨left,w⟩,leftOK,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨right,z⟩,rightOK,steps⟩ := bind_some_iff.mp steps
  obtain ⟨last,done,steps⟩ := bind_some_iff.mp steps
  cases last with
  | cons => cases steps
  | nil =>
    cases steps
    exact ⟨fn,a,b,ts,t,u,v,w,z,Runtime.tokenize_sound source,beginning,one,two,
      DynamicArgument.guard_ok names,leftOK,rightOK,done⟩

end JsProof.Test262.DynamicCoerce
