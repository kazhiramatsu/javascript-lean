import ObjectIntlDatePlainArray

/-!
Array.prototype.join on a previously mapped array of part values. Use the actual result object's length and data properties. The only bound on the UTF-16 output is the specification string length limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open DatePlain (Entry text render)
open Values (Number Text)
open ArrayJoin (item Visits read)
open ArraySearch (toLength truncate)
set_option exponentiation.threshold 4096

def join (o : Object) (r : ObjectId) : ArrayJoin.Ops Unit where
  base := ArrayJoin.Dense.base o r
  text h v := match v with
    | .primitive (.text units) => some (.normal units,h)
    | _ => none

variable {h : Heap Unit} {o : Object} {r k n : Nat}

theorem decoded {x : Number} (valid : Arrays.asLength x = some n) : toLength (truncate x) = n := by
  obtain ⟨bound,s,units,sign⟩ := (Arrays.asLength_iff ..).mp valid
  rw [ArraySearch.trunc_finite units,Nat.mul_div_cancel _ (by decide : 0 < 2^1074)]
  have low : n ≤ ArraySearch.limit := Nat.le_trans bound (by decide)
  rcases sign with zero|zero
  · rw [zero];exact Nat.min_eq_left low
  · subst n; cases s <;> rfl

theorem measure (length : Arrays.lengthOf o = some (n,true)) :
    ArrayJoin.measure (join o r) h r = some (.normal n,h) := by
  unfold Arrays.lengthOf at length
  cases got : o.own Assign.lengthKey with
  | none => rw [got] at length; cases length
  | some desc =>
    rw [got] at length
    cases desc with
    | accessor => cases length
    | data v w a b =>
      cases v <;> try contradiction
      rename_i d
      cases d <;> try contradiction
      rename_i x
      cases a <;> try contradiction
      cases b <;> try contradiction
      obtain ⟨_,ok,eq⟩ := Assign.map_some length
      cases eq
      have loaded : (join o r).base.get h r Assign.lengthKey =
          some (.normal (.primitive (.number x)),h) := by
        change ArrayJoin.Dense.fetch _ _ _ _ _ = _
        rw [ArrayJoin.Dense.fetch,got,guard,ite_eq_left rfl]
        rfl
      rw [ArrayJoin.length_read loaded]
      change some (Completion.normal (toLength (truncate x)),h) = _
      rw [decoded ok]

def Fields (o : Object) (k : Nat) (xs : List Entry) :=
  ∀ j e, item xs j = some e →
    o.own (Assign.indexKey (k+j)) = some (.fresh (text e.text))

theorem concatenated {xs : List Entry} {acc : Text}
    (data : Fields o k xs) (len : n = k+xs.length)
    (room : acc.length+(render xs).length ≤ 9007199254740991) :
    Visits (join o r) ⟨r,n,[]⟩ h k acc (.normal (acc ++ render xs),h) xs.length := by
  induction xs generalizing k acc with
  | nil =>
    rw [render,List.append_nil]
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq len))
  | cons e xs ih =>
    have got := data 0 e rfl
    have tail : Fields o (k+1) xs := by
      intro j x present
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact data (j+1) x present
    have next : n = k+1+xs.length := by rw [len,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    have current : (join o r).base.get h r (Assign.indexKey k) = some (.normal (text e.text),h) := by
      change ArrayJoin.Dense.fetch _ _ _ _ _ = _
      change o.own (Assign.indexKey k) = _ at got
      rw [ArrayJoin.Dense.fetch,got,guard,ite_eq_left rfl];rfl
    have element : read (join o r) h r k = some (.normal e.text,h) := by
      rw [ArrayJoin.read,current];rfl
    rw [render,List.length_append,←Nat.add_assoc] at room
    have append := Nat.le_trans (Nat.le_add_right _ _) room
    have keep : ArrayJoin.lead ⟨r,n,[]⟩ k acc = some acc := by
      cases k with
      | zero => rfl
      | succ =>
        have ok : acc.length + ([] : List Nat).length ≤ 9007199254740991 :=
          Nat.le_trans (Nat.le_add_right _ _) append
        change ArrayJoin.append acc [] = _
        rw [ArrayJoin.append,ite_eq_left ok,List.append_nil]
    have step : ArrayJoin.advance (join o r) ⟨r,n,[]⟩ h k acc = some (.normal (acc ++ e.text),h) :=
      ArrayJoin.advance_iff.mpr ⟨acc,e.text,keep,element,ite_eq_left append⟩
    rw [render,←List.append_assoc]
    exact .more (show k < n by rw [next]; exact Nat.le_add_right _ _) step
      (ih tail next (by rw [List.length_append];exact room))

theorem assembled {xs : List Entry} (len : Arrays.lengthOf o = some (xs.length,true))
    (data : Fields o 0 xs) (room : (render xs).length ≤ 9007199254740991) :
    ArrayJoin.Executes (join o r) h (.object r) (text []) (.normal (render xs),h) xs.length := by
  refine .ready ?_ (concatenated (r:=r) (acc:=[]) data (Nat.zero_add _).symm ?_)
  · rw [ArrayJoin.before_separator (i:=r) rfl (measure len)]
    rfl
  · rw [List.length_nil,Nat.zero_add]; exact room

end JsProof.Objects.Intl.DateFraction
