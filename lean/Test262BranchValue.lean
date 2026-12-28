import Test262BranchValueCatch

/-!
Conditional tests with explicit failure blocks. Every initializer, comparison and catch handler is read. Only matching primitive argument types are accepted for the wrapper constructors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchValue
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put realm)
open CompoundEnv (initial referenceError ctor)
open CompoundMissing (thrown unbound unbound_exact)
open ValueChoice (eval Runs eval_iff test)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def lex := ValueChoice.lex

namespace Read

def name : Reader String
  | ⟨.word "x",_⟩::t => some ("x",t)
  | ⟨.word "y",_⟩::t => some ("y",t)
  | ⟨.word "z",_⟩::t => some ("z",t)
  | _ => none

def scalar : Reader Datum
  | ⟨.word "NaN",_⟩::t => some (.number .nan,t)
  | t => ValueChoice.Read.data t

def atom : Reader Atom := fun ts =>
  match scalar ts with
  | some (d,t) => some (.data d,t)
  | none => do
    let (x,t) ← name ts
    pure (.name x,t)

def branch : Reader Branch := fun ts => do
  let (c,t) ← atom ts
  let (y,t) ← atom (← take [.word "?"] t)
  let (n,t) ← atom (← take [.colon] t)
  pure (⟨c,y,n⟩,t)

def argument : Reader Init
  | ⟨.word "new",_⟩::⟨.word "Object",_⟩::t => do
    pure (.construct .undef,← take [.lp,.rp] t)
  | ⟨.word "new",_⟩::t => do
    let (brand,t) ← ObjectBox.Read.ctor t
    let (d,t) ← scalar (← take [.lp] t)
    guard (ObjectBox.wrapperType (.primitive d) = some brand)
    pure (.construct d,← take [.rp] t)
  | ts => do
    let (d,t) ← scalar ts
    pure (.raw d,t)

def failure (ts : Tokens) : Option (Text × Tokens) := do
  let t ← AsyncFromSync.start "throw" ts
  textToken (← take [.word "new",.word "Test262Error",.lp] t)

def command : Reader Command
  | ⟨.word "var",_⟩::t => do
    let (x,t) ← name t
    let (a,t) ← argument (← take [.eq] t)
    pure (.declare x a,← take [.semi] t)
  | ⟨.word "if",_⟩::t => do
    let (b,t) ← branch (← take [.lp,.lp] t)
    let (arg,t) ← atom (← take [.rp,.word "!=="] t)
    let (msg,t) ← failure (← take [.rp,.lc] t)
    pure (.compare b arg msg,← take [.rp,.semi,.rc] t)
  | _ => none

def sequence : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (c,t) ← command t
    let (cs,t) ← sequence n t
    pure (c::cs,t)

def caught : Reader Program := fun t => do
  let (b,t) ← branch (← take [.lc] t)
  let (msg,t) ← failure (← take [.semi] t)
  let (again,t) ← branch (← take [.plus,.lp] t)
  let t ← take [.rp,.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.lp,.word "e",.word "instanceof",.word "ReferenceError",
    .rp,.word "!==",.word "true",.rp,.lc] t
  let (msg2,t) ← failure t
  pure (.caught b again msg msg2,← take [.plus,.lp,.word "e",.rp,.rp,.semi,.rc,.rc] t)

def script : Reader Program
  | ⟨.word "try",_⟩::t => caught t
  | ts => do
    let (cs,t) ← sequence 32 ts
    pure (.suite cs,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.BranchValue
