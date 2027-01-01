import FlowIntrinsicVerifyBridge

/-!
The non-configurable branch of propertyHelper. A single failed Set
supplies both the rejection and the write-probe witness. Its readback
must differ from the trial value. No restoration write is executed.
Deletion is attempted and the actual final descriptor is read again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicProbe
open Objects PropertyComposition Properties
open IntrinsicOwn (HasSlot)
open GeneratorMeta (V)
open Flow (Runs)
open Flow.ObjectEffect (lift normal require normal_iff inspect_iff require_iff)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {h t u : Heap S} {i : ObjectId} {k : Key} {old trial : V} {o : Object}
  {call : Calls S}

def frozen (call : Calls S) (i : ObjectId) (k : Key) (old trial : V) : Code S :=
  seq (locked i k old)
    (seq (observe call i k old true) (seq (nonEnumerable i k)
      (seq (writeProbe call i k old trial false)
        (seq (retain i k) (locked i k old)))))

theorem frozen_iff :
    Runs sys (frozen call i k old trial) h () t ↔
      Constants.FrozenProbe call h i k old trial ∧ t = h := by
  rw [frozen,seq_iff]
  constructor
  · rintro ⟨_,start,checking⟩
    obtain ⟨⟨obj,node,own⟩,rfl⟩ := locked_iff.mp start
    have get : Get call h i k (.object i) 1 (.normal old,h) := ⟨_,.own node own,.data⟩
    have set : Objects.Set call h i k trial (.object i) 1 (.normal false,h) :=
      ⟨_,.own node own,.readonly⟩
    obtain ⟨_,first,attrs⟩ := seq_iff.mp checking
    obtain ⟨_,read,_⟩ := observe_iff.mp first
    cases read.deterministic get
    obtain ⟨_,hidden,probe⟩ := seq_iff.mp attrs
    cases (inspect_iff.mp hidden).2
    obtain ⟨_,write,last⟩ := seq_iff.mp probe
    obtain ⟨_,put,compared⟩ := seq_iff.mp write
    cases (assign_iff.mp put).deterministic set
    obtain ⟨_,again,restored⟩ := seq_iff.mp compared
    obtain ⟨_,second,miss⟩ := observe_iff.mp again
    cases second.deterministic get
    cases (Runs.done_iff.mp restored).2
    obtain ⟨_,removed,after⟩ := seq_iff.mp last
    have failed := retain_iff.mp removed
    have keep : Properties.delete h i k = some (.normal false,h) := by
      rw [Properties.delete,node]
      simp only [own]
      rfl
    cases Option.some.inj (failed.symm.trans keep)
    obtain ⟨slot,rfl⟩ := locked_iff.mp after
    exact ⟨⟨get,Constants.hidden_frozen node own,set,
      ⟨_,_,set,get,miss,.inr ⟨rfl,rfl⟩⟩,keep,slot⟩,rfl⟩
  · rintro ⟨⟨get,_,set,⟨mid,_,attempt,read,miss,_⟩,failed,obj,node,own⟩,eq⟩
    subst t
    cases set.deterministic attempt
    have held : Runs sys (locked i k old) h () h :=
      locked_iff.mpr ⟨⟨obj,node,own⟩,rfl⟩
    have nonenum : Runs sys (nonEnumerable i k) h () h := by
      rw [nonEnumerable,inspect_iff,node,Option.bind_some,own]
      exact ⟨rfl,rfl⟩
    have write : Runs sys (writeProbe call i k old trial false) h () h :=
      seq_iff.mpr ⟨_,assign_iff.mpr set,seq_iff.mpr ⟨_,observe_iff.mpr ⟨_,read,miss⟩,.done⟩⟩
    exact ⟨_,held,seq_iff.mpr ⟨_,observe_iff.mpr ⟨_,get,(same_iff _ _).mpr rfl⟩,seq_iff.mpr
      ⟨_,nonenum,seq_iff.mpr ⟨_,write,seq_iff.mpr ⟨_,retain_iff.mpr failed,held⟩⟩⟩⟩⟩

theorem collision : ¬ Runs sys (frozen call i k old old) h () t := by
  intro run
  obtain ⟨⟨get,_,set,⟨_,_,attempt,read,miss,_⟩,_⟩,_⟩ := frozen_iff.mp run
  cases attempt.deterministic set
  cases read.deterministic get
  cases ((same_iff old old).mpr rfl).symm.trans miss

end JsProof.Test262.IntrinsicProbe
