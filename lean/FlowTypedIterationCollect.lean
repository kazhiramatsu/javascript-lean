import FlowTypedIterationNext

/-! One request per expected item and a mandatory final request. The
result identities, value / entry descriptors, and closing cursor are
checked against the VM's own log. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedIteration
open Objects (ObjectId Heap)
open Objects.Iteration.Indexed (Layout Cells World Answer viewNext)
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Iter (Row Delivered)
open Linear (Code machine fetch)
variable {S A : Type}

def collect (d : Driver S A) : Nat → Code (World S) (List (Tick S A))
  | 0 => (request d).bind fun z => .done [z]
  | n+1 => (request d).bind fun z =>
    (collect d n).bind fun zs => .done (z::zs)

inductive Recorded (d : Driver S A) : List Row → List (Tick S A) → Prop where
  | closed {z : Tick S A} (valid : z.lookup = (d.method,z.before.heap))
      (created : Objects.IteratorResult.Created z.before.heap d.layout.object .undef true
        z.reply.1 z.reply.2.heap)
      (stop : z.reply.2.cursor.source = none) : Recorded d [] [z]
  | item {z : Tick S A} {xs zs row}
      (valid : z.lookup = (d.method,z.before.heap))
      (got : Delivered d.layout z.before.heap row z.reply) (tail : Recorded d xs zs) :
      Recorded d (row::xs) (z::zs)

variable {d : Driver S A} {s t : World S} {xs : List Row}

def Checked (d : Driver S A) (s : World S) (xs : List Row) (t : World S) :=
  ∃ log, VM.Trace Linear.expansion (VM.start (collect d xs.length) s)
    (VM.start (.done log) t) ∧ Recorded d xs log

theorem checked_iff : Checked d s xs t ↔
    Objects.TypedArrays.Iter.Trace (fun h => d.access h = some (d.method,h))
      d.layout d.view d.cells s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · rintro ⟨log,run,ok⟩
      rw [VM.execution_iff,List.length_nil,collect,Runs.bind_iff] at run
      obtain ⟨z,u,req,tail⟩ := run
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail
      cases ok with
      | closed valid created stop =>
        obtain ⟨out,get,call,rfl,rfl⟩ := request_iff.mp ⟨req,valid⟩
        exact .done get call created stop
    · intro h
      cases h with
      | done get call created stop =>
        obtain ⟨req,valid⟩ := request_iff.mpr ⟨_,get,call,rfl,rfl⟩
        refine ⟨_,?_,.closed valid created stop⟩
        rw [VM.execution_iff,List.length_nil,collect,Runs.bind_iff]
        exact ⟨_,_,req,.done⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨log,run,ok⟩
      rw [VM.execution_iff,List.length_cons,collect,Runs.bind_iff] at run
      obtain ⟨z,u,req,tail⟩ := run
      obtain ⟨zs,v,rest,done⟩ := Runs.bind_iff.mp tail
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
      cases ok with
      | item valid got checked =>
        obtain ⟨out,get,call,rfl,rfl⟩ := request_iff.mp ⟨req,valid⟩
        exact .more get call got (ih.mp ⟨zs,VM.execution_iff.mpr rest,checked⟩)
    · intro h
      cases h with
      | more get call got tail =>
        obtain ⟨log,rest,checked⟩ := ih.mpr tail
        obtain ⟨req,valid⟩ := request_iff.mpr ⟨_,get,call,rfl,rfl⟩
        refine ⟨_,?_,.item valid got checked⟩
        rw [VM.execution_iff,List.length_cons,collect,Runs.bind_iff]
        exact ⟨_,_,req,Runs.bind_iff.mpr ⟨_,_,VM.execution_iff.mp rest,.done⟩⟩

theorem closed (run : Checked d s xs t) : t.cursor.source = none :=
  (checked_iff.mp run).finished

theorem stable (run : Checked d s xs t) (w : Witness) (c : Cells) :
    viewNext d.layout w c t = some (.normal (Objects.Iteration.Indexed.finish d.layout t)) :=
  (checked_iff.mp run).stays_closed w c

theorem remap {a b : Heap S → Prop} {p : Layout} {w : Witness} {cells : Cells}
    (ok : ∀ h, a h → b h)
    (run : Objects.TypedArrays.Iter.Trace a p w cells s xs t) :
    Objects.TypedArrays.Iter.Trace b p w cells s xs t := by
  induction run with
  | done lookup call made endOf => exact .done (ok _ lookup) call made endOf
  | more lookup call made _ ih => exact .more (ok _ lookup) call made ih

end JsProof.Flow.TypedIteration
