import Test262RegExpTextSeparator
import Test262RegExpLabel
import ObjectRegExpNamedSticky

/-! Literal creation in the split realm. Capture names are checked
separately within each top-level alternative. The global flag is kept
for the shared matchAll path, and construct expressions are excluded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpNamedSeparator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open StringFlags (Realm create)
open RegExpTextSeparator (Source)
open RegExpConstructor (Converted raw zero)
open RegExpTextSeparator (patternValue flagsValue)
open RegExpModifier (proto)
abbrev Literal := RegExpNames.Program

def make (x : Source) (h : World) : Option (Literal × ObjectId × Realm) := do
  guard (!x.construct && Strings.allowed x.pattern && proto.check h)
  let p ← RegExpLabel.compile x.pattern x.flags
  return (p,create ⟨h,{}⟩ x.flags)

structure Created (x : Source) (h : World) (p : Literal) (i : ObjectId) (r : Realm) : Prop where
  prototype : proto.Read h
  fresh : h.node i = none
  allocated : ∃ t, h.allocate (raw StringFlags.prototype) = (i,t) ∧
    t.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps {} 0 none) t (patternValue x) (.normal x.pattern,t) ∧
    Converted (RegExpMatch.nativeOps {} 0 none) t (flagsValue x) (.normal x.flags,t) ∧
    StringFlags.legal x.flags = true ∧
    Objects.Set getter t i RegExpExec.lastKey zero (.object i) 3 (.normal true,r.heap)
  code : RegExpLabel.branches x.pattern.length none {} x.pattern = some (p.body,p.names)
  flags : p.global = x.global ∧ p.unicode = false ∧ x.construct = false
  brand : StringFlags.original r.scope i = some x.flags
  receiver : r.heap.node i = some StringFlags.literal

theorem created (ok : make x h = some (p,i,r)) : Created x h p i r := by
  obtain ⟨_,path,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,compiled,done⟩ := Assign.bind_some_iff.mp more
  cases done
  obtain ⟨valid,base⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded path)
  obtain ⟨literal,small⟩ := Bool.and_eq_true_iff.mp valid
  have decl : x.construct = false := by
    cases eq : x.construct with
    | false => rfl
    | true => rw [eq] at literal;cases literal
  have alloc := StringFlags.fresh ⟨h,{}⟩ x.flags
  obtain ⟨_,parsed,_,global,unicode⟩ := RegExpLabel.faithful compiled
  let t := (h.allocate (raw StringFlags.prototype)).2
  refine ⟨RegExpMatch.Lookup.read base,alloc.1,
    ⟨t,rfl,h.node_allocate _,RegExpConstructor.convert_iff.mp
      (Strings.MatchCreation.primitive small _ t),?_,?_,RegExpConstructor.set_zero h _ getter 2⟩,
    parsed,⟨?_,?_,decl⟩,alloc.2.2.1,alloc.2.1⟩
  · unfold flagsValue
    rw [decl]
    cases mode : x.global <;> unfold Source.flags <;> rw [mode] <;>
      exact RegExpConstructor.convert_iff.mp rfl
  · unfold Source.flags;cases x.global <;> rfl
  · change p.global = _ at global
    rw [global,Source.flags]
    cases x.global <;> rfl
  · rw [unicode,Source.flags]
    cases x.global <;> rfl

end JsProof.Test262.RegExpNamedSeparator
