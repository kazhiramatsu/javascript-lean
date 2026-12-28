import Test262RelationMethodSyntax

/-!
All comparisons and exception constructors are read from the source. Restricted productions enforce the line terminator exclusions for throw and return. Repeated method assignments are allowed only on the one plain object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

namespace Read
open RelationOrder.Read (string literal boolean noLine word)
open ComputedReserved.Read (take)

def primitive : Tokens → Option (Datum × Tokens)
  | .standard ⟨.word "NaN",_⟩::t => some (.number .nan,t)
  | t => literal t

def input : Tokens → Option (Input × Tokens)
  | .standard ⟨.lb,_⟩::.standard ⟨.rb,_⟩::t => some (.array,t)
  | ts => do let (d,t) ← primitive ts; pure (.primitive d,t)

def owner : Target → List Runtime.Lexeme
  | .functionProto => [.word "Function",.dot,.word "prototype"]
  | .plain => [.word "F"]

def expr (target : Target) (ts : Tokens) : Option (Input × Tokens) := do
  let (v,t) ← input ts
  pure (v,← take (owner target) (← take [.word "instanceof"] t))

def throwNew (ts : Tokens) : Option (Getter × Tokens) := do
  let t ← take [.word "throw"] ts
  noLine t
  let (id,t) ← word (← take [.word "new"] t)
  let t ← take [.lp] t
  match id,t with
  | "DummyError",t => pure (.dummy,← take [.rp,.semi] t)
  | "Test262Error",.standard ⟨.str _,_⟩::t => pure (.harness,← take [.rp,.semi] t)
  | "Test262Error",t => pure (.harness,← take [.rp,.semi] t)
  | _,_ => none

def getterBody (flags dummy : Bool) (t : Tokens) : Option (Getter × Tokens) := do
  let t ← if flags then do
      let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "getterCalled",.comma,
        .word "false",.comma] t
      let (_,t) ← string t
      take [.rp,.semi,.word "getterCalled",.eq,.word "true",.semi] t
    else pure t
  match t with
  | .standard ⟨.word "return",_⟩::t => do
    noLine t
    pure (.array,← take [.word "Array",.dot,.word "prototype",.semi] t)
  | _ => do
    let (kind,t) ← throwNew t
    guard (dummy = (kind == .dummy))
    pure (kind,t)

def accessor (target : Target) (flags dummy : Bool) (ts : Tokens) :
    Option (Definition × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] ts
  let t ← take [.comma] (← take (owner target) t)
  let t ← match target with
    | .functionProto => take [.str (units "prototype")] t
    | .plain => take [.word "Symbol",.dot,.word "hasInstance"] t
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let (result,t) ← getterBody flags dummy t
  pure (.callable (.getter flags result),← take [.rc,.rc,.rp,.semi] t)

def prototype (ts : Tokens) : Option (Definition × Tokens) := do
  let t ← take [.word "Function",.dot,.word "prototype",.dot,.word "prototype",.eq] ts
  let (v,t) ← primitive t
  pure (.data v,← take [.semi] t)

def samePrefix (ts : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp] ts

def expected (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← boolean (← take [.comma] t)
  pure (b,← take [.rp,.semi] t)

def assertTrue (id : String) (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.word "assert",.lp,.word id,.comma] ts)
  take [.rp,.semi] t

def result (flags : Bool) (defn : Definition) (ts : Tokens) : Option Step := do
  let (arg,t) ← expr .functionProto (← take [.word "var",.word "result",.eq] ts)
  let t ← take [.semi] t
  if flags then
    let [] ← assertTrue "getterCalled" (← assertTrue "result" t) | none
    pure ⟨defn,arg,.asserted⟩
  else
    let (b,[]) ← expected (← take [.word "result"] (← samePrefix t)) | none
    pure ⟨defn,arg,.same b⟩

def throws (target : Target) (dummy : Bool) (defn : Definition) (ts : Tokens) : Option Step := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (kind,t) ← word t
  let fault ← match kind with
    | "DummyError" => if dummy then some Fault.dummy else none
    | "TypeError" => some .type
    | "Test262Error" => some .harness
    | _ => none
  let t ← take [.comma,.word "function",.lp,.rp,.lc] t
  let (arg,t) ← expr target t
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  pure ⟨defn,arg,.throws fault⟩

def onPrototype (ts : Tokens) : Option Step := do
  let (flags,t) := match take [.word "var",.word "getterCalled",.eq,.word "false",.semi] ts with
    | none => (false,ts)
    | some t => (true,t)
  let (dummy,t) := match take [.word "function",.word "DummyError",.lp,.rp,.lc,.rc] t with
    | none => (false,t)
    | some t => (true,t)
  let (defn,t) ← if flags || dummy then accessor .functionProto flags dummy t
    else prototype t <|> accessor .functionProto false false t
  result flags defn t <|> throws .functionProto dummy defn t

def assignment := take [.word "F",.lb,.word "Symbol",.dot,.word "hasInstance",.rb,.eq]
def closure := take [.word "function",.lp,.rp,.lc]

def reply : Tokens → Option (Reply × Tokens)
  | .standard ⟨.word "Symbol",_⟩::.standard ⟨.lp,_⟩::.standard ⟨.rp,_⟩::t =>
    some (.symbol,t)
  | .standard ⟨.lc,_⟩::.standard ⟨.rc,_⟩::t => some (.object,t)
  | t => do let (v,t) ← primitive t; pure (.value v,t)

def handler (ts : Tokens) : Option (Step × Tokens) := do
  let t ← take [.word "return"] (← closure (← assignment ts))
  noLine t
  let (v,t) ← reply t
  let t ← samePrefix (← take [.semi,.rc,.semi] t)
  let (left,t) ← expr .plain t
  let (answer,t) ← expected t
  pure (⟨.callable (.handler v),left,.same answer⟩,t)

def handlers : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (step,t) ← handler t
    pure (step::(← handlers n t))

def checkedNat (t : Tokens) : Option (Nat × Tokens) := do
  let .standard ⟨.number n,_⟩::t ← take [.comma] t | none
  guard (n ≤ 1)
  pure (n,← take [.rp,.semi] t)

def record (ts : Tokens) : Option Step := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,
    .word "var",.word "thisValue",.comma,.word "args",.semi] ts
  let t ← closure (← assignment t)
  let t ← take [.word "thisValue",.eq,.word "this",.semi,
    .word "args",.eq,.word "arguments",.semi,
    .word "callCount",.addEq,.number 1,.semi,.rc,.semi] t
  let (arg,t) ← expr .plain t
  let t ← samePrefix (← take [.semi] t)
  let (count,t) ← checkedNat (← take [.word "callCount"] t)
  let t ← take [.word "thisValue",.comma,.word "F",.rp,.semi] (← samePrefix t)
  let (length,t) ← checkedNat (← take [.word "args",.dot,.word "length"] (← samePrefix t))
  let t ← take [.word "args",.lb,.number 0,.rb,.comma] (← samePrefix t)
  let (v,t) ← literal t
  let [] ← take [.rp,.semi] t | none
  pure ⟨.callable .record,arg,.captured count length v⟩

def onObject (ts : Tokens) : Option (List Step) := do
  let t ← take [.word "var",.word "F",.eq,.lc,.rc,.semi] ts
  guard (!t.isEmpty)
  (do let (d,t) ← accessor .plain false false t; pure [← throws .plain false d t]) <|>
  (do let (v,t) ← primitive (← assignment t); pure [← throws .plain false (.data v) (← take [.semi] t)]) <|>
  (do pure [← record t]) <|>
  handlers 16 t

end Read

def parse (ts : Tokens) : Option Program :=
  (do pure ⟨.functionProto,[← Read.onPrototype ts]⟩) <|>
  (do pure ⟨.plain,← Read.onObject ts⟩)

end JsProof.Test262.RelationMethod
