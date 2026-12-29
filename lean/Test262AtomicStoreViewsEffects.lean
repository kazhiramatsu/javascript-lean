import Test262AtomicStoreViewsCompile

/-!
One serial history for each view. The three primitive conversions are interleaved with the two writes and the read. The call count covers valueOf on array inputs, excluding the separate index generators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

open AtomicNotify (Event)

def Item.trace (x : Item) (l : List Event) := x.events (x.events (x.events l))

def trace : List Item → List Event → List Event
  | [],l => l
  | x::xs,l => trace xs (x.trace l)

def calls : List Item → Nat
  | [] => 0
  | x::xs => (if x.hook then 3 else 0) + calls xs

/-- The first conversion precedes the sequentially consistent write.
The second precedes SameValue on the return value. The third feeds the
ordinary control write. Only after these writes are both operands read. -/
inductive Iteration (b : Body) (e : Element) (little : Bool) (x : Item)
    (h : Bytes) (l : List Event) : Bytes → List Event → Prop where
  | step : x.convert l = some (d,afterTarget) →
      store b.big d = some value →
      r.call = ⟨.write true value,.discard⟩ →
      Serial (format e) (span e little 3) [r] h k →
      (r.event (format e) (span e little 3)).order = .seqCst →
      (r.event (format e) (span e little 3)).noTear = true →
      x.convert afterTarget = some (d',afterExpected) →
      reference b.big d' = some ((format e).box r.reply.result) →
      x.convert afterExpected = some (d'',afterControl) →
      control b.big d'' = some sample →
      Accessed e little k (.sample sample) m →
      Accessed e little m (.shared 3 (.read false) (.control b.readLabel)) t →
      Iteration b e little x h l t afterControl

theorem Worked.step (ok : Worked b.big x value sample)
    (write : Accessed e little h (.shared 3 (.write true value) (.literal value b.storeLabel)) k)
    (copy : Accessed e little k (.sample sample) m)
    (read : Accessed e little m (.shared 3 (.read false) (.control b.readLabel)) t)
    (l : List Event) : Iteration b e little x h l t (x.trace l) := by
  obtain ⟨r,_,call,transfer,eq,flags⟩ := write.record
  obtain ⟨order,aligned⟩ := flags rfl
  have returned : reference b.big x.output = some ((format e).box r.reply.result) :=
    ok.expected.trans (congrArg some (Eq.symm eq))
  exact .step (x.converts l) ok.target call transfer order aligned (x.converts _)
    returned (x.converts _) ok.assign copy read

inductive Loop (b : Body) (e : Element) (little : Bool) :
    List Item → Bytes → List Event → Bytes → List Event → Prop where
  | nil : Loop b e little [] h l h l
  | cons : Iteration b e little x h l k z → Loop b e little xs k z t v →
      Loop b e little (x::xs) h l t v

theorem Assigned.loop (ok : Assigned b q code) (run : History e little h (code ++ tail) t)
    (l : List Event) : ∃ k, Loop b e little q h l k (trace q l) ∧ History e little k tail t := by
  induction ok generalizing h l with
  | nil => exact ⟨h,.nil,run⟩
  | @cons x value sample xs rest first _ ih =>
    cases run with
    | cons write more =>
      cases more with
      | cons copy more =>
        cases more with
        | cons read final =>
          obtain ⟨k,loop,boundary⟩ := ih final (x.trace l)
          exact ⟨k,.cons (first.step write copy read l) loop,boundary⟩

def invoke : Event → Bool
  | .call .. => true
  | _ => false

theorem append_one (l : List Event) (v : Event) :
    ((l ++ [v]).filter invoke).length =
      (l.filter invoke).length + (if invoke v then 1 else 0) := by
  induction l with
  | nil => cases v <;> rfl
  | cons a xs ih =>
    rw [List.cons_append,List.filter_cons,List.filter_cons]
    split
    · rw [List.length_cons,List.length_cons,ih,Nat.succ_add]
    · exact ih

theorem trace_count (q : List Item) (l : List Event) :
    ((trace q l).filter invoke).length = (l.filter invoke).length + calls q := by
  induction q generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [trace,ih,calls,← Nat.add_assoc]
    cases x with
    | mk hook output =>
      cases hook
      · rfl
      · change ((called (called (called l))).filter invoke).length + calls xs =
          ((l.filter invoke).length + 3) + calls xs
        unfold called
        repeat rw [append_one]
        rfl

inductive Replay (p : Program) (q : List Item) (little : Bool) :
    List Element → Bytes → List Event → Bytes → List Event → Prop where
  | nil : Replay p q little [] h l h l
  | cons : Loop p.loop e little q h l k z →
      History e little k (p.boundary.body AtomicViews.generators) m →
      Replay p q little es m z t v →
      Replay p q little (e::es) h l t v

theorem replay_visits (ok : Assigned p.loop q code)
    (run : Visits (p.target code).code little es h t) (l : List Event) :
    ∃ z, Replay p q little es h l t z ∧
      (z.filter invoke).length = (l.filter invoke).length + es.length * calls q := by
  induction run generalizing l with
  | nil => exact ⟨l,.nil,by rw [List.length_nil,Nat.zero_mul,Nat.add_zero]⟩
  | cons head _ ih =>
    obtain ⟨k,loop,boundary⟩ := ok.loop head l
    obtain ⟨z,rest,cnt⟩ := ih (trace q l)
    refine ⟨z,.cons loop boundary rest,?_⟩
    rw [cnt,trace_count,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm (calls q)]

end JsProof.Test262.AtomicStoreViews
