import Test262AnnexProperty

/-!
The current global is reserved at the ordinary realm slot. A Script var named global identifies it throughout the run. The checked descriptor helper updates the actual object heap, including its trial write, delete and optional restoration. Check the full heap and preserve unrelated properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

/-- A top-level var declared in Script code is nonconfigurable. -/
def alias : Objects.Descriptor := .data self true true false

def flags : Initial → Flags
  | .hidden => ⟨false,true⟩
  | _ => ⟨true,false⟩

abbrev clean (s : State) := s.globals.own (key "global") = some alias

def checked (d : Flags) (undo : Bool) (s : State) :=
  if undo || !d.configurable then s else {s with globals := s.globals.erase (key "f")}

def verify (d : Flags) (undo : Bool) (v : V) (s : State) : Option State := do
  guard (s.globals.own (key "global") = some alias)
  guard (s.globals.own (key "f") = some (d.data v))
  let h ← DescriptorScripts.verifyPresent (view s) globalId (key "f")
    (d.data v) (expectation d) undo
  let t := checked d undo s
  guard (h.extra.invalid = false)
  guard (h.nodes = (view t).nodes)
  guard (h.node globalId = some t.globals)
  guard (t.globals.own (key "global") = some alias)
  guard (t.globals.own (key "f") = afterProbe d undo v)
  pure t

structure Verified (d : Flags) (undo : Bool) (v : V) (s t : State) : Prop where
  before : clean s
  original : s.globals.own (key "f") = some (d.data v)
  result : t = checked d undo s
  ran : ∃ h, DescriptorScripts.verifyPresent (view s) globalId (key "f")
    (d.data v) (expectation d) undo = some h ∧ h.extra.invalid = false ∧
    h.nodes = (view t).nodes ∧ h.node globalId = some t.globals
  after : clean t
  slot : t.globals.own (key "f") = afterProbe d undo v

theorem verify_iff : verify d undo v s = some t ↔ Verified d undo v s t := by
  constructor
  · intro ok
    obtain ⟨_,before,ok⟩ := unpack ok
    obtain ⟨_,original,ok⟩ := unpack ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨_,nodes,ok⟩ := unpack ok
    obtain ⟨_,global,ok⟩ := unpack ok
    obtain ⟨_,after,ok⟩ := unpack ok
    obtain ⟨_,slot,eq⟩ := unpack ok
    cases eq
    exact ⟨allowed before,allowed original,rfl,⟨_,ran,allowed valid,allowed nodes,
      allowed global⟩,allowed after,allowed slot⟩
  · rintro ⟨before,original,rfl,⟨_,ran,valid,nodes,global⟩,after,slot⟩
    exact repack (permit before) (repack (permit original) (repack ran
      (repack (permit valid) (repack (permit nodes) (repack (permit global)
      (repack (permit after) (repack (permit slot) rfl)))))))

theorem Verified.restore (ok : Verified d true v s t) : t = s := ok.result

theorem Verified.fixed (ok : Verified d undo v s t) (locked : d.configurable = false) :
    t = s := by rw [ok.result,checked,locked];cases undo <;> rfl

theorem Verified.removed (ok : Verified d false v s t) (canDelete : d.configurable = true) :
    t.globals.own (key "f") = none ∧
    t = {s with globals := s.globals.erase (key "f")} := by
  rw [ok.slot,afterProbe,ok.result,checked,canDelete]
  exact ⟨rfl,rfl⟩

theorem Verified.other (ok : Verified d undo v s t) (apart : k ≠ key "f") :
    t.globals.own k = s.globals.own k := by
  rw [ok.result,checked]
  split
  · rfl
  · exact Objects.Object.own_erase_other _ apart

end JsProof.Test262.AnnexGlobal
