import Test262ArrowCaptureRead

/-!
The strictness of the enclosing Script affects ordinary this conversion
and the permitted formal names. The lexical arrows have no own this or
new.target. The replay checks every externally requested observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← grammar ts | none
  if p.mode = m then some p else none

theorem read_iff {m ts p} :
    read m ts = some p ↔ grammar ts = some (p,[]) ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,parsed,ok⟩ := GeneratorMeta.unpack ok
    cases t with
    | cons _ _ => cases ok
    | nil =>
      change (if q.mode = m then some q else none) = some p at ok
      split at ok
      · cases ok; exact ⟨parsed,by assumption⟩
      · cases ok
  · rintro ⟨parsed,mode⟩
    refine GeneratorMeta.repack parsed ?_
    change (if p.mode = m then some p else none) = some p
    rw [ite_eq_left mode]

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
    execute strict p = some p.required

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  have permit : p.mode.includes strict = true := (read_iff.mp parsed).2.symm ▸ mode
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff permit).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  have permit : p.mode.includes strict = true := (read_iff.mp parsed).2.symm ▸ mode
  exact ⟨mode,ts,p,toks,parsed,(check_iff permit).mpr result⟩

theorem Pass.result {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ grammar ts = some (p,[]) ∧ p.mode = m ∧
      execute strict p = some p.required ∧ p.actual = p.required := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  obtain ⟨all,chosen⟩ := read_iff.mp parsed
  have permit : p.mode.includes strict = true := chosen.symm ▸ mode
  exact ⟨ts,p,toks,all,chosen,result,normalized.mp ((check_iff permit).mpr result)⟩

theorem Pass.sloppy {strict src} (ok : Pass .sloppy strict src) : strict = false := by
  have mode := ok.1
  cases strict <;> first | rfl | cases mode

end JsProof.Test262.ArrowCapture
