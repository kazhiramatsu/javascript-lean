import FlowResizePrototypeRealm
import FlowResizeLengthCreate
import FlowTypedResizeBlock

/-! The same realm admits ordinary inherited access but rules out the
identical string result on a canonical invalid integer index. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizePrototype
open TypedRABPrototype (realm receiver changed accessor call initial)
open Objects.Prototypes (legacyKey)
open Objects.Proxies (inert)
open Objects.Assign (indexKey)
open Objects.Resizable (Block)
open Flow.OrdinaryAccess (lookup unchanged get get_iff set set_iff)
open Flow.PrototypeGraph (silent silent_iff)
open Flow.Linear (machine)
open DataViewFlow (Trace)
variable {p : TypedRABPrototype.Program} {le live : Bool} {b t : Block} {v : Objects.Value}
open TypedRABPrototype (Tokens lexAll parse verify)
open TypedRABRestored (snap opening)
open TypedResizeComposition (adjust adjust_iff)

def Made (p : TypedRABPrototype.Program) (le : Bool) :=
  Trace (ResizeLength.build ⟨0,some p.count⟩ .int8 p.start false 0 1)
    () (.ok (snap .int8 le p.count (initial p)).record) ()

theorem made_iff : Made p le ↔ Objects.TypedArrays.Region.Constructed
    (opening .int8 p.count p.start) 1 () (.ok (snap .int8 le p.count (initial p)).record,()) :=
  ResizeLength.build_iff (s:=⟨0,some p.count⟩) (e:=.int8) (n:=p.start)
    (fixed:=false) (id:=0)

def Contrast (p : TypedRABPrototype.Program) :=
  Trace (Flow.OrdinaryAccess.get dispatch 1 (indexKey p.index) (.object 1) 2)
    (changed p) (.normal (.primitive (.text p.inherited))) (changed p)

theorem contrast_iff : Contrast p ↔
    Objects.get call (changed p) 1 (indexKey p.index) (.object 1) 2 =
    some (.normal (.primitive (.text p.inherited)),changed p) :=
  Flow.VM.execution_iff.trans (get_iff dispatches _ _ _ _)

structure Actions (p : TypedRABPrototype.Program) (le : Bool) (b t : Block) : Prop where
  constructed : Made p le
  setter : Installed p
  assigned : ResizeRestored.Set .int8 le p.count p.index p.value (initial p) b
  loaded : Seen p le b true (TypedRABPrototype.number p.expected)
  shrunk : Trace (adjust 0 p.next true) b true t
  after : Seen p le t false .undef
  contrast : Contrast p

theorem actions_iff : Actions p le b t ↔ TypedRABPrototype.Actions p le b t :=
  ⟨fun h => ⟨made_iff.mp h.constructed,installed_iff.mp h.setter,ResizeRestored.set_iff.mp h.assigned,
      seen_iff.mp h.loaded,adjust_iff.mp h.shrunk,seen_iff.mp h.after,contrast_iff.mp h.contrast⟩,
   fun h => ⟨made_iff.mpr h.constructed,installed_iff.mpr h.setter,ResizeRestored.set_iff.mpr h.assigned,
      seen_iff.mpr h.loaded,adjust_iff.mpr h.shrunk,seen_iff.mpr h.after,contrast_iff.mpr h.contrast⟩⟩

theorem bypass (ok : Actions p le b t) : Contrast p ∧
    ¬ TypedStorage.Read call (snap .int8 le p.count t) (changed p) (indexKey p.index)
      (.object 1) 2 (.normal (.primitive (.text p.inherited))) (changed p) := by
  refine ⟨ok.contrast,fun h => ?_⟩
  have eq := (TypedStorage.read_iff.mp ok.after.2).symm.trans (TypedStorage.read_iff.mp h)
  cases eq

def Checked (p : TypedRABPrototype.Program) := ∀ le, ∃ b t, Actions p le b t

theorem checked_iff : Checked p ↔ TypedRABPrototype.Passed p :=
  forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ => actions_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABPrototype.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABPrototype.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizePrototype
