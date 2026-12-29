import Test262ModuleSourceRefusalQueue

/-!
Certify all three callers against one loaded trap file. Host refusal
at the reserved specifier is explicit. In its absence, the missing
self-binding alone would be a link failure and could not certify this
test. The two branches of the helper observe different error classes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRefusal
open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)
open DynamicSource (Phase)

structure Graph where
  entry : File
  gate : File
  phased : File
  ordinary : File
  multiline : File

def Graph.files (g : Graph) := [g.entry,g.gate,g.phased,g.ordinary,g.multiline]

structure Contents where
  program : Program
  trap : Trap
  phased : Importer
  ordinary : Importer
  multiline : Importer

def decode (g : Graph) : Option Contents := do
  let p ← Read.decode g.entry.source
  let t ← parse Read.trap g.gate
  let a ← parse Read.importer g.phased
  let b ← parse Read.importer g.ordinary
  let c ← parse Read.importer g.multiline
  return ⟨p,t,a,b,c⟩

structure Reads (g : Graph) (c : Contents) : Prop where
  script : ∀ strict, Read.Reads strict g.entry.source c.program
  gate : Parsed Read.trap g.gate c.trap
  phased : Parsed Read.importer g.phased c.phased
  ordinary : Parsed Read.importer g.ordinary c.ordinary
  multiline : Parsed Read.importer g.multiline c.multiline

theorem decoded {g c} (h : decode g = some c) : Reads g c := by
  obtain ⟨p,entry,tail⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨t,gate,tail⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨a,phase,tail⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨b,ordinary,tail⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨d,last,done⟩ := Objects.Assign.bind_some_iff.mp tail
  cases done
  exact ⟨Read.decoded entry,parsed gate,parsed phase,parsed ordinary,parsed last⟩

def edge (path : String) (f : File) (gate : String) (kind : Kind) (i : Importer) : Bool :=
  decide (path = f.name) && decide (i.side = gate) && layout kind i

def Contents.valid (c : Contents) (g : Graph) :=
  ModuleSourceBinding.unique g.files && decide (c.trap.path = g.gate.name) &&
  decide (Modules.resolve c.trap.table 4 c.trap.goal = some .absent) &&
  edge c.program.ordinary g.ordinary g.gate.name .ordinary c.ordinary &&
  edge c.program.phased g.phased g.gate.name .phased c.phased &&
  edge c.program.multiline g.multiline g.gate.name .multiline c.multiline

structure Refused (path : String) (f : File) (gate : String) (kind : Kind) (i : Importer) : Prop where
  request : path = f.name
  parsed : Checked kind i
  order : requests i = [(.evaluation,gate),(kind.phase,denied)]
  abort : ∀ (σ : Type) (host : Host) (link : σ → Status × σ) (s : σ),
    host .evaluation gate = none → ∀ id, host kind.phase denied = some id →
      load host link s (requests i) = (.denied id,s) ∧ allowed (.denied id) = true

theorem fails {path f gate kind i} (ok : edge path f gate kind i = true) :
    Refused path f gate kind i := by
  simp only [edge,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨name,side⟩,good⟩ := ok
  subst gate
  have h := checked good
  exact ⟨name,h,order h,fun _ host link s a _ b => ⟨preempt h host link s a b,rfl⟩⟩

structure Verified (g : Graph) (c : Contents) : Prop where
  read : Reads g c
  distinct : ModuleSourceBinding.unique g.files = true
  self : c.trap.path = g.gate.name
  unresolved : Modules.Resolves c.trap.table c.trap.goal .absent
  first : Refused c.program.ordinary g.ordinary g.gate.name .ordinary c.ordinary
  second : Refused c.program.phased g.phased g.gate.name .phased c.phased
  third : Refused c.program.multiline g.multiline g.gate.name .multiline c.multiline
  rejectSyntax : allowed .syntaxError = false
  rejectSuccess : allowed .linked = false
  sequence : ∀ t, Queue.Success t

def check : List File → Bool
  | [entry,gate,a,b,c] =>
    let graph : Graph := ⟨entry,gate,a,b,c⟩
    match decode graph with
    | some body => body.valid graph
    | none => false
  | _ => false

def Pass (files : List File) := ∃ g c, files = Graph.files g ∧ Verified g c

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  split at ok
  next entry gate a b c =>
    dsimp only at ok
    split at ok
    next body read =>
      simp only [Contents.valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨names,self⟩,absent⟩,first⟩,second⟩,third⟩ := ok
      exact ⟨⟨entry,gate,a,b,c⟩,body,rfl,decoded read,names,self,Modules.resolve_sound absent,
        fails first,fails second,fails third,rfl,rfl,Queue.succeeds⟩
    next => contradiction
  next => contradiction

end JsProof.Test262.ModuleSourceRefusal
