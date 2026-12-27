import Test262SpeciesCaptureCtor

/-! Read the function, declaration order, direct call, and the complete
sequence of SameValue assertions. A counter, this and an explicitly
returned array are a single optional extension of the arguments form. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16500

namespace JsProof.Test262.SpeciesCaptures
open Objects

abbrev Tokens := SpeciesScripts.Tokens
abbrev Reader := SpeciesScripts.Reader
abbrev lexAll := AccessorScan.lexAll

inductive Operation where
  | map
  | filter
  | edit (method : SpeciesEdits.Method) (arguments : List SpeciesScripts.Initializer)
  deriving Lean.ToExpr, Repr

structure Detail where
  count : Scalar
  prototype : SpeciesScripts.Reference
  expected : String
  deriving Lean.ToExpr, Repr

structure Claims where
  length : Scalar
  first : Scalar
  extra : Option Detail
  deriving Lean.ToExpr, Repr

structure Program where
  fn : String
  code : Code
  source : String
  items : List Scalar
  operation : Operation
  claims : Claims
  deriving Lean.ToExpr, Repr

private def distinctNames : List String → Bool
  | [] => true
  | x :: xs => SpeciesScripts.Parser.name x && !xs.contains x && distinctNames xs

private def integer : Scalar → Bool
  | .constant (.whole _ n) => decide (n ≤ ArraySearch.limit)
  | _ => false

private def supported : Operation → Bool
  | .map | .filter => true
  | .edit _ args => args.all (fun arg => match arg with
    | .scalar s => integer s
    | _ => false)

private def allowed (fn : String) : SpeciesScripts.Reference → Bool
  | .hostArray => true
  | .name id => id == fn
  | _ => false

def valid (p : Program) : Bool :=
  let declared := [p.fn,p.code.args,p.source]
  p.items.all integer && supported p.operation && integer p.claims.first && integer p.claims.length &&
    match p.code.globals,p.claims.extra with
    | none,none => distinctNames declared
    | some g,some claims =>
      distinctNames (g.receiver :: g.result :: g.count :: g.existing :: declared) &&
      decide (g.start ≤ ArraySearch.limit) && decide (g.amount ≤ 1) &&
      integer claims.count && allowed p.fn claims.prototype &&
      [g.receiver,g.existing,p.fn,p.code.args,p.source].contains claims.expected
    | _,_ => false

namespace Parser

private def body (id : String) : Tokens → Option Tokens
  | .word name :: .gt :: .word "arguments" :: .semi :: rest => do
    guard (name == id)
    return rest
  | _ => none

private def extended (self args result : String) : Reader (String × Code) := fun xs => do
  let .word "var" :: .word count :: .gt :: .decimal start :: .semi :: rest := xs | none
  let (.assign true existing (.array [] false),rest) ← SpeciesScripts.Parser.statement rest | none
  let .word "var" :: .word fn :: .gt :: .word "function" :: .lp :: .rp :: .lc :: rest := rest | none
  let .word id :: .word "+=" :: .decimal amount :: .semi :: .word owner :: .gt ::
      .word "this" :: .semi :: tail := rest | none
  guard (id == count && owner == self)
  let .word "return" :: .word name :: .semi :: .rc :: .semi :: more ← body args tail | none
  guard (name == existing)
  return ((fn,⟨args,some ⟨self,result,count,start,amount,existing⟩⟩),more)

def declarations : Reader (String × Code)
  | .word "var" :: .word receiver :: .comma :: .word args :: .comma :: .word result ::
      .semi :: rest => extended receiver args result rest
  | .word "var" :: .word args :: .semi :: .word "var" :: .word fn :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: rest => do
    let .rc :: .semi :: more ← body args rest | none
    return ((fn,⟨args,none⟩),more)
  | _ => none

def setup (fn : String) : Reader (String × List Scalar) := fun xs => do
  let (.assign true id (.array items false),rest) ← SpeciesScripts.Parser.statement xs | none
  let (.write (.name owner) k (.record none),rest) ← SpeciesScripts.Parser.statement rest | none
  guard (owner == id && k == ArraySpecies.ctorKey)
  let (.write (.ctor ref) key (.named which),tail) ← SpeciesScripts.Parser.statement rest | none
  guard (ref == id && key == ArraySpecies.speciesKey && which == fn)
  return ((id,items),tail)

private def invocation (id : String) : Reader Operation := fun xs => do
  if let some (⟨m,.name target,false,some (.routine 0 .empty)⟩,tail) := SpeciesScripts.Parser.call xs then
    guard (target == id)
    match m with
    | .map => return (.map,tail)
    | .filter => return (.filter,tail)
    | _ => none
  let (⟨m,.name target,false,args⟩,tail) ← SpeciesEdits.Parser.call xs | none
  guard (target == id)
  return (.edit m args,tail)

def method (g : Option Exports) (id : String) : Reader Operation := fun xs => do
  match g with
  | none => invocation id xs
  | some names =>
    let .word result :: .gt :: tail := xs | none
    guard (result == names.result)
    invocation id tail

private def argsClaims (id : String) : Reader (Scalar × Scalar) := fun xs => do
  let (.assertValue (.length name len),rest) ← SpeciesScripts.Parser.statement xs | none
  let (.index target 0 expected,tail) ← SpeciesEdits.Parser.statement rest | none
  guard (name == id && target == id)
  return ((len,expected),tail)

private def identity (id : String) : Tokens → Option String
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word result :: .comma ::
      .word expected :: tail => do
    guard (result == id)
    let [] ← AccessorScripts.Parser.endAssertion tail | none
    return expected
  | _ => none

def assertions (code : Code) (xs : Tokens) : Option Claims := do
  match code.globals with
  | none =>
    let ((length,first),[]) ← argsClaims code.args xs | none
    return ⟨length,first,none⟩
  | some g =>
    let (.assertValue (.same count n),tail) ← SpeciesScripts.Parser.statement xs | none
    let (.assertValue (.proto self proto),tail) ← SpeciesScripts.Parser.statement tail | none
    guard (count == g.count && self == g.receiver)
    let ((length,first),rest) ← argsClaims code.args tail
    let expected ← identity g.result rest
    return ⟨length,first,some ⟨n,proto,expected⟩⟩

def program (xs : Tokens) : Option Program := do
  let ((fn,code),rest) ← declarations xs
  let ((source,items),rest) ← setup fn rest
  let (op,last) ← method code.globals source rest
  return ⟨fn,code,source,items,op,← assertions code last⟩

end Parser

private def direct (tok : Lex.Token) : Bool :=
  match tok.kind with
  | .word "Math" | .word "Number" | .sign false => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all direct)
  let p ← Parser.program (ts.map Lex.Token.kind)
  guard (valid p)
  return p

theorem parsed {ts : Lex.Tokens} {p : Program} (ok : parse ts = some p) :
    valid p = true := by
  obtain ⟨_,_,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,_,rest⟩ := Assign.bind_some_iff.mp body
  cases closed : valid q with
  | false => rw [closed] at rest;cases rest
  | true => rw [closed] at rest;cases rest;exact closed

end JsProof.Test262.SpeciesCaptures
