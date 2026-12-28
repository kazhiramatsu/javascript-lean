import Test262TemplateTagsRead

/-!
Execution equivalences for mixed, strict-only and sloppy-only tagged-template scripts, each tied to an independently tokenized and completely consumed body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTags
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
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open TemplateSteps (collect collect_iff Collected)

def check : Program → Bool
  | .list p => (Arguments.runBoth p).isSome
  | .pair undef x y => (Receiver.pair undef undef x y).isSome
  | .member s => (Receiver.member false s).isSome

def Effects (strict : Bool) : Program → Prop
  | .list p => Arguments.Observed p
  | .pair undef x y => Receiver.Pair strict undef x y
  | .member s => Receiver.member strict s = some ()

theorem present {x : Option Unit} : x.isSome = true ↔ x = some () := by
  cases x with
  | none => constructor <;> intro h <;> cases h
  | some value => cases value; exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem check_iff {strict : Bool} {p : Program} (permit : p.mode.includes strict = true) :
    check p = true ↔ Effects strict p := by
  cases p with
  | list p => exact present.trans Arguments.both_iff
  | pair undef x y =>
    have mode : strict = undef := by
      cases strict <;> cases undef <;> first | rfl | cases permit
    subst strict
    exact present.trans Receiver.pair_iff
  | member s =>
    change (Receiver.member false s).isSome = true ↔ Receiver.member strict s = some ()
    exact present.trans (Receiver.member_iff.trans Receiver.member_iff.symm)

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
    Effects strict p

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

end JsProof.Test262.TemplateTags
