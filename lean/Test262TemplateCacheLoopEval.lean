import Test262TemplateCacheLoopRow

/-!
Each direct eval compiles a distinct body and invokes a new anonymous
function. Its loop iterations still share the same inner syntax node.
No captured outer binding is read after the next outer iteration starts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

namespace Read

def opening (name : String) := take [.word "for",.lp,.word "let",.word name,.eq,.number 0,
  .semi,.word name,TemplateCache.Scanner.less,.number 2,.semi]

def header (name : String) (ts : Tokens) : Option Tokens := do
  take [.increment,.rp,.lc] (← AsyncFromSync.start name (← opening name ts))

def inner : Reader Code := fun ts => do
  let t ← take [.lp,.word "function",.lp,.rp,.lc] ts
  let (body,t) ← TemplateCache.Read.tag (← header "b" t)
  pure (body,← take [.semi,.rc,.rc,.rp,.lp,.rp,.semi] t)

end Read

def entered (w : State) := (closure w "" 0).2

theorem enters (w) : Advance w (entered w) := (allocated w "" 0).1

def again (l : Code) (a : Nat) (w : State) := row l (some a) (entered w)
def outer (l : Code) := twice (again l) done

def Inner (l : Code) (a : Nat) (w : State) := Executed l (some a) (entered w)
def Ran (l : Code) (w : State) (rows : Row × Row) :=
  Iterates (Inner l) done 0 w [rows.1,rows.2] (done rows.2)

theorem inner_moves (ok : Inner l a w r) : Advance w (done r) :=
  (enters w).trans (Executed.moves ok)

theorem inner_iff (good : Coherent w) : again l a w = some r ↔ Inner l a w r :=
  row_iff ((enters _).coherent good)

theorem outer_iff (good : Coherent w) : outer l w = some rows ↔ Ran l w rows := by
  obtain ⟨first,second⟩ := rows
  rw [outer,twice_iff,Ran,two_runs]
  constructor
  · rintro ⟨a,b⟩
    have first := (inner_iff good).mp a
    exact ⟨first,(inner_iff ((inner_moves first).coherent good)).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨(inner_iff good).mpr a,(inner_iff ((inner_moves a).coherent good)).mpr b⟩

theorem Ran.pattern (ok : Ran l w rows) (good : Coherent w) :
    rows.1.1.tagArgs.pointer = rows.1.2.tagArgs.pointer ∧
    TemplateCache.Apart rows.1.2.tagArgs.pointer rows.2.1.tagArgs.pointer ∧
    rows.2.1.tagArgs.pointer = rows.2.2.tagArgs.pointer := by
  obtain ⟨first,second⟩ := two_runs.mp ok
  have g₁ := (enters w).coherent good
  have g₂ := (enters _).coherent ((inner_moves first).coherent good)
  obtain ⟨a,b⟩ := two_runs.mp first
  obtain ⟨c,_⟩ := two_runs.mp second
  have across := identity (a.advance.coherent g₁) b.call.issued
    ((push_advance b.push).trans (enters _)) c.call.issued
  exact ⟨(Executed.equal first g₁).1,across.2.2.1 (by decide),(Executed.equal second g₂).1⟩

def engine (a : Nat) : EvalResult.Engine Code State where
  parse := fun s => do pure (.body false (← TemplateCache.scriptText Read.inner s))
  eval := fun direct _ code w => do
    guard direct
    let r ← again code a w
    pure (.normal .undef,done r)

theorem performs (strict : Bool) (good : Coherent w)
    (source : TemplateCache.scriptText Read.inner s = some l) (ok : Inner l a w r) :
    EvalResult.Performs (engine a) true ⟨strict,true⟩ (.primitive (.text s)) w
      (.normal .undef) (done r) :=
  .complete (body := l) (directive := false) (c := .normal .undef)
    rfl rfl (repack source rfl) (repack (permit rfl) (repack ((inner_iff good).mpr ok) rfl))

theorem blocked (strict : Bool) (s : Text) (a : Nat) (w) :
    EvalResult.perform (engine a) false ⟨strict,true⟩ (.primitive (.text s)) w = none := rfl

theorem Ran.evals (ok : Ran l w rows) (good : Coherent w)
    (source : TemplateCache.scriptText Read.inner s = some l) (strict : Bool) :
    TemplateCache.Parsed Read.inner s l ∧
    EvalResult.Performs (engine 0) true ⟨strict,true⟩ (.primitive (.text s)) w
      (.normal .undef) (done rows.1) ∧
    EvalResult.Performs (engine 1) true ⟨strict,true⟩ (.primitive (.text s)) (done rows.1)
      (.normal .undef) (done rows.2) := by
  obtain ⟨first,second⟩ := two_runs.mp ok
  exact ⟨TemplateCache.parsed source,performs strict good source first,
    performs strict ((inner_moves first).coherent good) source second⟩

end JsProof.Test262.TemplateCacheLoop
