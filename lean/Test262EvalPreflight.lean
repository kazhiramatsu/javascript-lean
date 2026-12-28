import Test262EvalPreflightEffects
import Test262Reflexivity

/-!
Unmodified Script, independent caller strictness, complete nested eval argument and the exact execution witnessed by the same check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,tokens,parsed,(check_iff p).mpr result⟩

theorem exact_body {m ts p} (ok : read m ts = some p) :
    readBody p.test.call.text = some p.test.body := by
  obtain ⟨parsed,_,_⟩ := read_iff.mp ok
  obtain ⟨⟨⟨s,c⟩,tail⟩,_,parsed⟩ := unpack parsed
  obtain ⟨b,body,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  have projection : (⟨s,c,b⟩ : Scenario) = p.test := (Prod.mk.inj (Option.some.inj parsed)).1
  rw [← projection]
  exact body

structure Result (caller : Bool) (p : Scenario) (g : Object) (s : State)
    (c : EvalResult.Completion) (t : State) : Prop extends Witness caller p g s c t where
  source : Recovered p.call.text p.body
  applied : EvalResult.Performs (engine p.shell.place) true ⟨caller,p.call.direct⟩
    (.primitive (.text p.call.text)) s (EvalResult.transfer c) t

theorem Pass.effects {m caller src} (ok : Pass m caller src) :
    ∃ ts p g s c t, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Read.admitted m p = true ∧ p.shell.typed p.call p.body = true ∧ Result caller p g s c t := by
  obtain ⟨mode,ts,p,lexed,parsed,verified⟩ := ok
  obtain ⟨g,s,c,t,w⟩ := verified caller mode
  obtain ⟨source,typed,admitted⟩ := validated parsed
  exact ⟨ts,p.test,g,s,c,t,lexed,(read_iff.mp parsed).1,admitted,typed,w,source,
    .complete rfl rfl (decoded (exact_body parsed)) w.effect⟩

end JsProof.Test262.EvalPreflight
