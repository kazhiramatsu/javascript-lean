import Test262TemporalIncrementBag

/-!
Initialize operands in declaration order. since and until may use either one as receiver. Converting the other Temporal operand precedes option reads and cannot discard any prior object.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}

structure Ids where
  receiver : ObjectId
  other : ObjectId
  source : ObjectId
  date : ObjectId

inductive Operands (r : Realm) (w : World S) (p : Program) : ObjectId → ObjectId → World S → Prop where
  | one {a u} : TemporalInvalid.New r w p.first.input a u → p.second = none →
      p.receiverFirst = true → Operands r w p a a u
  | two {a b u t} {item : Fixture} :
      TemporalInvalid.New r w p.first.input a u → p.second = some item →
      TemporalInvalid.New r u item.input b t → Operands r w p
        (if p.receiverFirst then a else b) (if p.receiverFirst then b else a) t

structure Context (r : Realm) (w : World S) (p : Program) (ids : Ids) : Prop where
  live : Live r p.site w
  clean : Clean r w
  receiver : Ready r w p.site.family ids.receiver
  other : p.kind = .difference → Ready r w p.site.family ids.other
  options : Table r w p.layout ids.source ids.date

variable {ids : Ids}

theorem Context.preserved (h : Context r w p ids) (e : w.extendsHeap t) : Context r t p ids :=
  ⟨h.live.preserved e,h.clean.preserved e,h.receiver.preserved e,
    fun diff => (h.other diff).preserved e,h.options.preserved e⟩

theorem operands (r : Realm) (w : World S) (ok : Checked p) :
    ∃ a b t, Operands r w p a b t ∧ Ready r t p.site.family a ∧
      (p.kind = .difference → Ready r t p.site.family b) ∧ w.extendsHeap t := by
  obtain ⟨a,u,one,ready,wu⟩ := TemporalInvalid.new_value r w ok.input
  have aux := ok.aux
  unfold Program.auxiliary at aux
  split at aux
  · cases eq : p.second with
    | none => rw [eq] at aux; cases aux
    | some item =>
      rw [eq] at aux
      obtain ⟨b,t,two,other,ut⟩ :=
        TemporalInvalid.new_value r u (x := item.input) (f := p.site.family) aux
      have recvr := ready.preserved ut
      refine ⟨_,_,_,.two one eq two,?_,?_,World.append wu ut⟩
      · split
        · exact recvr
        · exact other
      · intro _
        split
        · exact other
        · exact recvr
  · rw [Bool.and_eq_true] at aux
    exact ⟨a,a,u,.one one (Option.isNone_iff_eq_none.mp aux.1) aux.2,ready,fun _ => ready,wu⟩

def Setup (r : Realm) (w : World S) (p : Program) (ids : Ids) (t : World S) : Prop :=
  ∃ u, Operands r w p ids.receiver ids.other u ∧ Built r u p.layout ids.source ids.date t

theorem setup (live : Live r p.site w) (clean : Clean r w) (ok : Checked p) :
    ∃ ids t, Setup r w p ids t ∧ Context r t p ids ∧ w.extendsHeap t := by
  obtain ⟨a,b,u,ops,recvr,other,wu⟩ := operands r w ok
  obtain ⟨i,d,t,done,table,ut⟩ := build u r ok
  have wt := World.append wu ut
  exact ⟨⟨a,b,i,d⟩,t,⟨u,ops,done⟩,⟨live.preserved wt,clean.preserved wt,recvr.preserved ut,
    fun diff => (other diff).preserved ut,table⟩,wt⟩

def Convert (r : Realm) (p : Program) (ids : Ids) (w t : World S) : Prop :=
  if p.kind = .difference then TemporalInvalid.BeforeString r w ids.other false t else w = t

theorem converted (pre : Context r w p ids) :
    ∃ t, Convert r p ids w t ∧ w.extendsHeap t := by
  unfold Convert
  by_cases diff : p.kind = .difference
  · obtain ⟨t,copy,wt⟩ := TemporalInvalid.before false (pre.other diff)
    exact ⟨t,by rw [ite_eq_left diff]; exact copy,wt⟩
  · exact ⟨w,by rw [ite_eq_right diff],World.unchanged _⟩

end JsProof.Test262.TemporalIncrement
