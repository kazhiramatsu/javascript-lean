import Test262ScalarConstructorRead

/-!
Source witnesses retain the strictness gate. The delete helper cannot certify sloppy-mode completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarConstructor
open JsProof.Values JsProof.Objects
open PrototypeGlobals (key parent root global ctor functionPrototype objectPrototype)
open IntrinsicOwn (Reads Present)
open PrototypeGuards (Fixed Refuses)

def Pass (mode : Mode) (strict : Bool) (source : String) :=
  mode.allows strict = true ∧
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs mode p

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (allowed : mode.allows strict = true) :
    Pass mode strict (script strict raw) :=
  ⟨allowed,ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass m strict source) :
    m.allows strict = true ∧
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved m p = true := by
  obtain ⟨mode,ts,p,spell,read,run⟩ := ok
  exact ⟨mode,ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.strict_delete (ok : Pass .strictHelper strict source) :
    strict = true ∧ ∃ t j, DeleteEffect t j := by
  obtain ⟨mode,_,_,_,_,run⟩ := ok
  cases run with
  | delete done => exact ⟨mode,_,_,done⟩

theorem Pass.write (ok : Pass .helper strict source) : ∃ t j, WriteEffect t j := by
  obtain ⟨_,_,_,_,_,run⟩ := ok
  cases run with
  | write done => exact ⟨_,_,done⟩

theorem Pass.property (ok : Pass .bare strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      ((p = .absent (BufferSlots.Read.ascii "parseInt") ∧ Missing) ∨
       (p = .enumeration (BufferSlots.Read.ascii "prototype") (BufferSlots.Read.ascii "prototype") ∧
        Hidden)) := by
  obtain ⟨_,ts,p,spell,read,run⟩ := ok
  refine ⟨ts,p,spell,read,?_⟩
  cases run with
  | absent done => exact .inl ⟨rfl,done⟩
  | hidden done => exact .inr ⟨rfl,done⟩

end JsProof.Test262.ScalarConstructor
