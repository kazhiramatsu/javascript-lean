import Test262ClassFieldKeysLog

/-!
One source claim covers the complete key-capture and instance phases,
all descriptor checks and any requested observation of the push log.
The helper flag here denotes the additional compareArray include.
propertyHelper is mandatory on both branches.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

def finish (h : World) : Option (List Text) → Option World
  | none => some h
  | some xs => compare h xs

def Ended (h : World) (opt : Option (List Text)) (t : World) :=
  finish h opt = some t ∧
  match opt with
  | none => h = t
  | some xs => Compared h xs t

theorem finish_iff {h t : World} {opt} : finish h opt = some t ↔ Ended h opt t := by
  refine ⟨fun ok => ⟨ok,?_⟩,fun ok => ok.1⟩
  cases opt with
  | none => exact Option.some.inj ok
  | some _ => exact compared ok

def Program.run (p : Program) : Option World := do
  let h ← p.setup.run
  let (site,t) ← runner.run h p.items
  let u ← checks site t p.probes
  finish u p.compare

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.compare.isSome = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Realized (h : World) (items : List Item) (site : Site) (t : World) :=
  ClassProcess.Finished runner h items site t ∧
    ∃ before ps after, ClassStatic.blank h "C" = some (site.cls,before) ∧
      Ordered before items ps after ∧
      items.map (fun e => (e.isStatic,e.init)) = ps.map (fun e => (e.isStatic,e.init)) ∧
      ∀ other w, runner.keys before items = some (other,w) → ps = other ∧ after = w

theorem realized_iff {h t : World} {items site} :
    runner.run h items = some (site,t) ↔ Realized h items site t := by
  rw [ClassProcess.run_iff]
  refine ⟨fun ok => ⟨ok,?_⟩,fun ok => ok.1⟩
  obtain ⟨_,_,_,cls,keys,same,unique⟩ := ok.once
  exact ⟨_,_,_,cls,ordered (ClassProcess.keys_iff.mp keys),same,unique⟩

def Passed (p : Program) (w : World) :=
  ∃ h site t u, p.setup.run = some h ∧ Realized h p.items site t ∧
    Checked site t p.probes u ∧ u.extra = t.extra ∧ Ended u p.compare w

variable {p : Program} {w : World} {helpers : Bool}

theorem run_iff : p.run = some w ↔ Passed p w := by
  constructor
  · intro ok
    obtain ⟨_,beginning,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    have checked := checks_iff.mp seen
    exact ⟨_,_,_,_,beginning,realized_iff.mp ran,checked,checked.locals,finish_iff.mp done⟩
  · rintro ⟨_,_,_,_,beginning,ran,seen,_,done⟩
    exact repack beginning (repack (realized_iff.mpr ran)
      (repack (checks_iff.mpr seen) (finish_iff.mpr done)))

theorem Passed.unique {t} (left : Passed p w) (right : Passed p t) :
    w = t := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem accept_iff : p.accept helpers = true ↔
    p.compare.isSome = helpers ∧ ∃ w, Passed p w := by
  rw [Program.accept,Bool.and_eq_true]
  constructor
  · rintro ⟨mode,ok⟩
    refine ⟨of_decide_eq_true mode,?_⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some _ => exact ⟨_,run_iff.mp ran⟩
  · rintro ⟨mode,_,ok⟩
    rw [run_iff.mpr ok]
    exact ⟨decide_eq_true mode,rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p w, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.compare.isSome = helpers ∧ Passed p w

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) := by
  obtain ⟨matchesMode,_,result⟩ := accept_iff.mp checked
  exact ⟨_,_,_,lexedWith lexAll bind comment lex mode,read,matchesMode,result⟩
end JsProof.Test262.ClassFieldKeys
