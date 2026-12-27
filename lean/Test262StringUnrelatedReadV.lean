import ObjectStringProtocolAbsence
import Test262StringEditionEffects

/-! A getter at a distinct symbol can remain installed on the very
prototype visited by the primitive GetV. The ES2025 route preserves all
earlier nodes while allocating the transient wrapper. The amended
route omits that allocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringProtocolUnrelated
open Objects
open Strings.Protocol (Executed Extends)
open StringScripts (World wrapperPrototype)
open StringEdition (Call Setup boxing family getter ops Own)

def key (p : Setup) (a : Call) := Strings.Protocol.key (ops p) a.input

def Missed (p : Setup) (a : Call) (h t : World) : Prop :=
  ∃ o i, Assign.wrapper wrapperPrototype a.input.pattern = some o ∧
    Boxing.New h o i t ∧
    Boxing.Executes boxing h .valueOf a.input.pattern
      ⟨.normal i,t,[.box a.input.pattern (.normal i)]⟩ ∧
    t.extra = StringEdition.remember h.extra i a.input.pattern ∧
    Search t i (key p a) 3 none ∧
    Get (getter p.message) t i (key p a) a.input.pattern 3 (.normal .undef,t)

def Dispatch (p : Setup) (a : Call) (origin h t : World) : Prop :=
  p.property ≠ key p a ∧ Missed p a h t ∧ Extends h t ∧ Own p t ∧
    Executed .es2025 (ops p) a.input h (.normal none,t) ∧
    Executed .tc39_3009 (ops p) a.input origin (.normal none,origin)

theorem keeps (own : Own p h) (more : Extends h t) : Own p t := by
  obtain ⟨o,hit,desc⟩ := own
  exact ⟨o,more _ _ hit,desc⟩

theorem absent {p : Setup} {a : Call} {h : World}
    (kind : p.target.accepts a.pattern = true)
    (valid : StringEdition.supported a.pattern = true)
    (miss : Search h p.target.proto (key p a) 2 none) :
    ∃ t, Missed p a h t ∧ Extends h t ∧
      (ops p).primitiveGet h a.input.pattern (key p a) = some (.normal .undef,t) := by
  obtain ⟨o,i,t,built,ran,fresh,data⟩ :=
    Boxing.wrapped boxing h (StringEdition.boxable valid) (mode:=.valueOf) (by trivial)
  obtain ⟨proto,noSymbol⟩ :=
    StringEdition.wrapper_symbol built (StringEdition.symbol a.method.hook)
  have more : Extends h t := fresh.kept
  have chain : Search t i (key p a) 3 none :=
    .parent fresh.shape noSymbol (proto.trans (family kind).1) (more.preserves miss)
  have got : Get (getter p.message) t i (key p a) a.input.pattern 3 (.normal .undef,t) :=
    ⟨none,chain,.absent⟩
  refine ⟨t,⟨o,i,built,fresh,Boxing.run_iff.mp ran,data,chain,got⟩,more,?_⟩
  change StringEdition.read p h (.primitive a.pattern) _ = _
  rw [StringEdition.read,ran]
  exact get_iff.mp got

theorem dispatch {p : Setup} {a : Call} {h : World}
    (own : Own p h) (kind : p.target.accepts a.pattern = true)
    (valid : StringEdition.supported a.pattern = true)
    (miss : Search h p.target.proto (key p a) 2 none) (origin : World) :
    ∃ t, Dispatch p a origin h t := by
  obtain ⟨t,lookup,more,read⟩ := absent kind valid miss
  obtain ⟨old,_⟩ := Strings.Protocol.absent_primitive (ops:=ops p) (a:=a.input)
    rfl (fun _ impossible => by cases impossible) (family kind).2 read
  refine ⟨t,?_,lookup,more,keeps own more,old,StringEdition.skip a p origin⟩
  obtain ⟨_,hit,present⟩ := own
  exact Strings.Protocol.different_key hit present miss

end JsProof.Test262.StringProtocolUnrelated
