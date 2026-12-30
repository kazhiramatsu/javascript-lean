import Test262RestArgumentsRun

/-!
Read each actual list, elision, leading formal and comparison from the complete token sequence. An unrestricted return newline or mismatched rest name cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestArguments
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)

abbrev lex := TemplateValues.lex

def number (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken ts
  guard (n ≤ Arrays.maxLength)
  pure (n,t)

def numbers (stop : Lexeme) : Nat → Tokens → Option (List Nat × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [stop] ts then return ([],rest)
    let (x,t) ← number ts
    if let some rest := take [stop] t then return ([x],rest)
    let (xs,t) ← numbers stop n (← take [.comma] t)
    pure (x::xs,t)

def literal : Nat → Tokens → Option (List (Option Nat) × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    if let some t := take [.comma] ts then
      let (xs,t) ← literal n t
      return (none::xs,t)
    let (x,t) ← number ts
    if let some rest := take [.rb] t then return ([some x],rest)
    let (xs,t) ← literal n (← take [.comma] t)
    pure (some x::xs,t)

def prefixNames : List String := ["a","b","c","d","e"]

def lead : List String → Tokens → Option (Nat × Tokens)
  | [],ts => do pure (0,← take [.word "...",.word "args",.rp] ts)
  | x::xs,ts => do
    if let some t := take [.word "...",.word "args",.rp] ts then return (0,t)
    let (n,t) ← lead xs (← take [.word x,.comma] ts)
    pure (n+1,t)

def lengthBody (x : String) (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.lc,.word "return"] ts)
  take [.word x,.dot,.word "length",.semi,.rc] t

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def message (ts : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] ts)
  take [.rp,.semi] t

def expectation (input : Input) (ts : Tokens) : Option (Probe × Tokens) := do
  let (n,t) ← number (← take [.comma] ts)
  pure (⟨input,.size n⟩,← message t)

def index (ts : Tokens) : Option (Probe × Tokens) := do
  let (n,t) ← lead prefixNames (← take [.lp,.word "function",.lp] (← same ts))
  let t ← take [.rp,.lp] (← lengthBody "args" t)
  let (xs,t) ← numbers .rp 33 t
  expectation (.direct false n xs) t

def invokeInput (ts : Tokens) : Option (Input × Tokens) := do
  let t ← take [.word "af",.dot] (← same ts)
  if let some u := take [.word "apply",.lp,.word "null",.comma,.lb] t then
    let (xs,t) ← literal 33 u
    return (.apply xs,← take [.rp] t)
  let t ← take [.word "call",.lp,.word "null"] t
  if let some t := take [.rp] t then return (.call [],t)
  let (xs,t) ← numbers .rp 33 (← take [.comma] t)
  pure (.call xs,t)

def sequence (named : Bool) : Nat → Tokens → Option Program
  | 0,_ => none
  | n+1,ts => do
    let (p,t) ← if named then
        do let (a,t) ← invokeInput ts
           expectation a t
      else index ts
    if t.isEmpty then return [p]
    pure (p :: (← sequence named n t))

def shape (ts : Tokens) : Option Program := do
  let t ← same (← take [.lc] ts)
  let t ← message (← take [.word "a",.dot,.word "constructor",.comma,.word "Array"] t)
  let t ← message (← take [.word "assert",.lp,.word "Array",.dot,.word "isArray",
    .lp,.word "a",.rp] t)
  let (xs,t) ← numbers .rp 33 (← take [.rc,.word "af",.lp] t)
  let [] ← take [.semi] t | none
  pure [⟨.direct true 0 xs,.constructor⟩]

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "function",.word "af",.lp,.word "...",.word "a",.rp] ts then
    if let some u := lengthBody "a" t then return ← sequence true 20 u
    return ← shape t
  sequence false 20 ts


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.RestArguments
