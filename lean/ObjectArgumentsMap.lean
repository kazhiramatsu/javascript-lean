import ObjectArguments
import ObjectDefineOwn

/-! A mapped argument index has a writable data descriptor and a
binding with the same value. The materialized descriptor tracks
parameter writes. Synchronizing a successful property operation with
the binding implements the parameter-map update, including detachment.
The map entry can only disappear. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arguments
open Properties

structure Binding where
  value : Value
  linked : Bool
  deriving DecidableEq, Repr

def Binding.sync (b : Binding) (entry : Option Descriptor) : Binding :=
  if b.linked then
    match entry with
    | some (.data v w ..) => ⟨v,w⟩
    | _ => ⟨b.value,false⟩
  else b

def Binding.coherent (b : Binding) (entry : Option Descriptor) : Prop :=
  b.linked = true → ∃ e c, entry = some (.data b.value true e c)

def protect (value : Value) (d : Fields) : Fields :=
  match d.value, d.writable with
  | none, some false => { d with value := some value }
  | _,_ => d

def afterDefine (value : Value) (d : Fields) : Binding :=
  if d.accessor then ⟨value,false⟩ else ⟨d.value.getD value,d.writable.getD true⟩

variable {o t : Object} {k : Key} {d : Fields} {x y : Value} {e c : Bool}

theorem sync_disabled (x : Value) (item : Option Descriptor) :
    (Binding.mk x false).sync item = ⟨x,false⟩ := rfl

theorem sync_coherent (b : Binding) (entry : Option Descriptor) :
    (b.sync entry).coherent entry := by
  obtain ⟨value,flag⟩ := b
  cases flag with
  | false => intro h; cases h
  | true =>
    cases entry with
    | none => intro h; cases h
    | some desc =>
      cases desc with
      | accessor => intro h; cases h
      | data v w en conf =>
        cases w with
        | false => intro h; cases h
        | true => exact fun _ => ⟨en,conf,rfl⟩

theorem sync_unchanged {b : Binding} {entry : Option Descriptor}
    (ok : b.coherent entry) : b.sync entry = b := by
  obtain ⟨v,flag⟩ := b
  cases flag with
  | false => rfl
  | true =>
    obtain ⟨en,conf,rfl⟩ := ok rfl
    rfl

theorem sync_once (b : Binding) (entry : Option Descriptor) :
    (b.sync entry).sync entry = b.sync entry :=
  sync_unchanged (sync_coherent b entry)

-- For a live link the materialized data property already contains the
-- value that DefineOwnProperty copies on a writable-to-false transition.
theorem protect_equivalent (live : o.own k = some (.data x true e c)) (fields : Fields) :
    define o k (protect x fields) = define o k fields := by
  obtain ⟨en,config,val,w,getter,setter⟩ := fields
  cases val with
  | some => rfl
  | none =>
    cases w with
    | none => rfl
    | some flag =>
      cases flag with
      | true => rfl
      | false =>
        unfold define
        rw [live]
        rfl

theorem sync_define (live : o.own k = some (.data x true e c))
    (applied : Applied o k d t) :
    (Binding.mk x true).sync (t.own k) = afterDefine x d := by
  obtain ⟨next,ok,entry⟩ := applied.result
  unfold Properties.Allowed at ok
  rw [live] at ok
  have same : d.merge (.data x true e c) = next := ok.2.2
  rw [entry,← same,afterDefine,Fields.merge]
  cases flag : d.accessor <;> rfl

theorem sync_sever (live : o.own k = some (.data x true e c))
    (applied : Applied o k d t) (no : d.accessor = false) (off : d.writable = some false) :
    (Binding.mk x true).sync (t.own k) = ⟨d.value.getD x,false⟩ := by
  rw [sync_define live applied,afterDefine,no,off]
  rfl

theorem sync_accessor (live : o.own k = some (.data x true e c))
    (applied : Applied o k d t) (changed : d.accessor = true) :
    (Binding.mk x true).sync (t.own k) = ⟨x,false⟩ := by
  rw [sync_define live applied,afterDefine,changed]
  rfl

theorem sync_delete (o : Object) (k : Key) (x : Value) :
    (Binding.mk x true).sync ((o.erase k).own k) = ⟨x,false⟩ := by
  rw [Object.own_erase]
  rfl

theorem sync_set (o : Object) (k : Key) (x y : Value) (e c : Bool) :
    (Binding.mk x true).sync ((o.put k (.data y true e c)).own k) = ⟨y,true⟩ := by
  rw [Object.own_put]
  rfl

theorem sync_other (live : o.own k = some (.data x true e c)) {q : Key}
    (ne : k ≠ q) (applied : Applied o q d t) :
    (Binding.mk x true).sync (t.own k) = ⟨x,true⟩ := by
  rw [applied.frame.2.2 k ne,live]
  rfl

end JsProof.Objects.Arguments
