import Test262CompletionFlowBlocks

/-!
Complete control Scripts require at least one supported control
construct. Expressions are primitive literals and checked loop header
operations. Reject directives rather than guess strictness. With is
limited to its own noStrict profile. No string is evaluated as a
second layer of source by these statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open AsyncFromSync (take tight finish)
open JsProof.Test262.Runtime (Lexeme)

def parseAt (inner : Parser) (ctx : Context) : Reader Statement
  | ⟨.semi,_⟩ :: ts => some (.blank,ts)
  | ⟨.lc,line⟩ :: ts => block inner ctx (⟨.lc,line⟩ :: ts)
  | ⟨.word "if",_⟩ :: ts => branchBody inner ctx ts
  | ⟨.word "for",_⟩ :: ts => forLoop inner ctx ts
  | ⟨.word "switch",_⟩ :: ts => switchBlock inner ctx ts
  | ⟨.word "try",_⟩ :: ts => attempt inner ctx ts
  | ⟨.word "with",_⟩ :: ts => do
    guard (!ctx.strict)
    let (body,ts) ← inner ctx (← take [.lp,.lc,.rc,.rp] ts)
    return (.withEmpty body,ts)
  | ⟨.word "break",_⟩ :: ts => jump ctx true ts
  | ⟨.word "continue",_⟩ :: ts => jump ctx false ts
  | ⟨.word "throw",_⟩ :: ts => do
    let (v,ts) ← literal (← tight ts)
    return (.raise v,← finish ts)
  | ⟨.word "do",_⟩ :: ts => once inner ctx [] ts
  | ⟨.word "while",_⟩ :: ts => do
    let (condition,ts) ← condition ctx (← take [.lp] ts)
    let (body,ts) ← inner {ctx with inLoop := true} (← take [.rp] ts)
    return (.loop .none condition .none body,ts)
  | ⟨.word "outer",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "do",_⟩ :: ts => do
    guard (!ctx.labels.contains "outer")
    let nested := {ctx with labels := "outer" :: ctx.labels,looping := "outer" :: ctx.looping}
    let (body,ts) ← once inner nested ["outer"] ts
    return (.label "outer" body,ts)
  | ⟨.word "test262id",_⟩ :: ⟨.colon,_⟩ :: ts => do
    guard (!ctx.labels.contains "test262id")
    let (body,ts) ← inner {ctx with labels := "test262id" :: ctx.labels} ts
    return (.label "test262id" body,ts)
  | ts => do
    let (v,ts) ← literal ts
    return (.value v,← finish ts)

def readAt : Nat → Parser
  | 0 => fun _ _ => none
  | n+1 => parseAt (readAt n)

def hasWith (ts : Tokens) := ts.any fun t => decide (t.lexeme = .word "with")

def hasControl (ts : Tokens) := ts.any fun t =>
  match t.lexeme with
  | .word "do" | .word "while" | .word "for" | .word "if" | .word "with" |
    .word "switch" | .word "try" | .word "test262id" => true
  | _ => false

def directive : Tokens → Bool
  | ⟨.str _,_⟩ :: _ => true
  | _ => false

def read (sloppy strict : Bool) (ts : Tokens) : Option Script := do
  guard (hasWith ts = sloppy)
  guard (!(sloppy && strict))
  guard (hasControl ts && !directive ts)
  let names := declared ts
  guard (names.all variableName)
  let ctx : Context := {strict,names}
  let (setup,ts) ← optionalInitial ctx ts
  let (items,[]) ← statements (readAt 12) ctx ts.length ts | none
  return ⟨names,setup,.block items⟩

def driver (sloppy : Bool) : Driver Script :=
  ⟨read sloppy,fun _ => false,fun p => p.run 24 8⟩

theorem refused_with (ts : Tokens) : read true true ts = none := by
  rw [read]
  cases hasWith ts <;> rfl

theorem parsed {sloppy strict ts p} (ok : read sloppy strict ts = some p) :
    hasWith ts = sloppy ∧ ¬(sloppy = true ∧ strict = true) ∧ directive ts = false ∧
      p.names = declared ts ∧ p.names.all variableName = true := by
  rw [read] at ok
  obtain ⟨_,flavor,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,allowed,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,control,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,keys,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨⟨_,tail⟩,_,ok⟩ := GeneratorMeta.unpack ok
  cases tail <;> cases ok
  have test := ScopeEval.allowed control
  rw [Bool.and_eq_true,Bool.not_eq_true'] at test
  refine ⟨ScopeEval.allowed flavor,?_,test.2,rfl,ScopeEval.allowed keys⟩
  rintro ⟨rfl,rfl⟩
  cases allowed

end JsProof.Test262.Completions.Flow
