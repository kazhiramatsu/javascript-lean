import Test262LiteralParamsTransfer

/-!
Complete object method invocation and paired closure observations. Both probe references are checked against the inner string parsed by ScopeEval. Only a non-strict direct evaluation introducing the supported var binding into the caller is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralParams
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open ParameterScope (Target Dispatch Ticket deliver)
open CallParameter (Output before installRest captureBody returnToScript evaluate interval)
open AsyncFromSync (take finish textToken)
open CallParameter (slot firstName lastName)
open CallParameter.Read (capture probe)

def lex := CallParameter.lex

structure Program where
  gen : Bool
  early : Bool
  outer : Text
  code : Text
  first : Text
  last : Text
  deriving Lean.ToExpr

def read (early : Bool) (t : Runtime.Tokens) : Option Program := do
  let (outer,t) ← textToken (← take [.word "var",.word "x",.eq] t)
  let t ← take [.semi,.word "var",.word (firstName early),.comma,.word (lastName early),.semi,.lp,.lc] t
  let (gen,t) := match t with
    | ⟨.star,_⟩::t => (true,t)
    | t => (false,t)
  let t ← take [.word "m",.lp] t
  let t ← if early then do
      let t ← capture (firstName early) (← take [.word "_",.eq] t)
      take [.comma] t
    else pure t
  let (code,t) ← textToken (← take [.word "...",.lb,.word (slot early),.eq,
    .lp,.word "eval",.lp] t)
  let dst := if early then lastName early else firstName early
  let t ← capture dst (← take [.rp,.comma] t)
  let t ← take [.rp,.rb,.rp,.lc] t
  let t ← if early then pure t else finish (← capture (lastName early) t)
  let t ← take [.rc,.rc,.dot,.word "m",.lp,.rp] t
  let t ← if gen then take [.dot,.word "next",.lp,.rp] t else pure t
  let (x,t) ← probe (firstName early) (← take [.rp,.semi] t)
  let (y,[]) ← probe (lastName early) t | none
  pure ⟨gen,early,outer,code,x,y⟩

def parse (t : Runtime.Tokens) : Option Program := read false t <|> read true t

def project (p : Program) : CallParameter.Program :=
  .rest (.expr p.gen) p.early p.outer p.code p.first p.last

def check (p : Program) := CallParameter.check (project p)

def Observed (p : Program) :=
  Dispatch (target p.gen) none expected ∧
    ∃ out, drive p.gen p.early p.outer p.code p.gen = some out ∧
      out.param = .text p.first ∧ out.last = .text p.last

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,CallParameter.check_iff,project,CallParameter.Observed]
  constructor
  · rintro ⟨out,call,left,right⟩
    exact ⟨(entry p.gen).2.1,out,drive_iff.mpr ⟨rfl,CallParameter.drive_iff.mp call⟩,left,right⟩
  · rintro ⟨_,out,call,left,right⟩
    exact ⟨out,CallParameter.drive_iff.mpr (drive_iff.mp call).2,left,right⟩

theorem retained {p} (ok : Observed p) :
    ∃ out, drive p.gen p.early p.outer p.code p.gen = some out ∧
      ScopeEval.Performed false (interval (.expr p.gen) p.early) p.code
        ⟨⟨"x",some (.text p.first)⟩,.caller⟩ ∧
      out.caller = .text p.outer ∧ p.first = p.last ∧
      out.iterator.history = [.step true,.step true] := by
  obtain ⟨_,out,entered,left,right⟩ := ok
  have direct := CallParameter.drive_iff.mpr (drive_iff.mp entered).2
  obtain ⟨v,performed,caller,a,b,iter⟩ := CallParameter.effects direct
  have first := Datum.text.inj (a.symm.trans left)
  have last := Datum.text.inj (b.symm.trans right)
  subst v
  exact ⟨out,entered,performed,caller,last,iter⟩

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨m,ts,p,tokens,parsed,step⟩ := ok
  exact ⟨m,ts,p,tokens,parsed,check_iff.mpr step⟩

theorem sloppy_only (src : String) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.LiteralParams
