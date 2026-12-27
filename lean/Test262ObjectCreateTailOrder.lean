import Test262ObjectCreateTailRun

/-!
Key order is observed by real array positions. A successful negative
inequality check at any visited position proves equality with the actual
array read, even if reading would have called a getter. No comparison
with an unvisited suffix is inferred.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectCreate (World State address evaluate assign hooks postInc record quietChain)

variable {h t : World} {i src position : Nat} {x buf index : String} {s : Text}

theorem buffer_address (found : buffer h buf = some i) :
    h.extra.lookup buf = some (.object i) := by
  rw [buffer] at found
  obtain ⟨j,addr,found⟩ := unpack found
  obtain ⟨_,_,found⟩ := unpack found
  obtain ⟨_,_,found⟩ := unpack found
  obtain ⟨_,_,done⟩ := unpack found
  cases done
  rw [ObjectCreate.address] at addr
  obtain ⟨v,lookup,hit⟩ := unpack addr
  cases v with
  | object id => cases hit; exact lookup
  | _ => cases hit

theorem pushed (ok : saved h src buf s = some t) :
    ∃ arr n before after, buffer h buf = some arr ∧ src ≠ arr ∧
      h.node arr = some before ∧ Arrays.lengthOf before = some (n,true) ∧
      t.node arr = some after ∧ after.own (Assign.indexKey n) = some (.fresh (.primitive (.text s))) ∧
      Arrays.lengthOf after = some (n+1,true) ∧ t.extra = h.extra := by
  rw [saved] at ok
  obtain ⟨arr,target,ok⟩ := unpack ok
  obtain ⟨_,apart,ok⟩ := unpack ok
  obtain ⟨u,push,done⟩ := unpack ok
  cases done
  have input : ObjectBox.Step (projected h arr) (.push buf (.primitive (.text s))) u := push
  obtain ⟨j,n,before,after,addr,first,len,node,write,grew,_⟩ := ObjectBox.Step.alias_write input
  have lookup : h.extra.lookup buf = some (.object j) := addr
  cases Objects.Value.object.inj (Option.some.inj ((buffer_address target).symm.trans lookup))
  exact ⟨arr,n,before,after,target,of_decide_eq_true (guarded apart),first,len,node,write,grew,rfl⟩

theorem strict_name {item : V} (same : ObjectBox.strict item (.primitive (.text s)) = true) :
    item = .primitive (.text s) := by
  cases item with
  | primitive p => cases p <;> exact of_decide_eq_true same
  | _ => exact of_decide_eq_true same

theorem equal_read {o : Object} (node : h.node src = some o)
    (shown : Creation.visible o (.string s) = true)
    (ok : checked h src buf index false position s = some t) :
    ∃ arr next after, buffer h buf = some arr ∧ src ≠ arr ∧
      postInc h.extra index = some (num position,next) ∧
      Objects.Get hooks.call {h with extra := next} arr (Assign.indexKey position) (.object arr)
        h.nodes.length (.normal (.primitive (.text s)),after) ∧
      t = record after (.same (flag false) (flag false)) := by
  rw [checked] at ok
  obtain ⟨arr,target,ok⟩ := unpack ok
  obtain ⟨_,apart,ok⟩ := unpack ok
  obtain ⟨⟨old,next⟩,count,ok⟩ := unpack ok
  obtain ⟨_,value,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨r,after⟩,got,ok⟩ := unpack ok
  have number : old = num position := of_decide_eq_true (guarded value)
  cases number
  cases r with
  | normal item =>
    obtain ⟨obj,observed,rest⟩ := unpack ok
    obtain ⟨_,asserted,finish⟩ := unpack rest
    have lookup := Objects.get_iff.mpr got
    obtain ⟨_,_,read⟩ := lookup
    have preserved : after.node src = some o :=
      Creation.read_kept ObjectCreate.stable read _ _ node
    cases Option.some.inj (observed.symm.trans preserved)
    have present : (o.own (.string s)).isSome = true := by
      rw [Creation.visible] at shown
      cases found : o.own (.string s) with
      | none => rw [found] at shown; cases shown
      | some => rfl
    have answer : ((!ObjectBox.strict item (.primitive (.text s))) &&
        (o.own (.string s)).isSome) = false :=
      of_decide_eq_true (guarded asserted)
    have equality : ObjectBox.strict item (.primitive (.text s)) = true := by
      rw [present] at answer
      cases value : ObjectBox.strict item (.primitive (.text s)) with
      | false => rw [value] at answer; cases answer
      | true => rfl
    have written : t = record after (.same (flag false) (flag false)) := by
      cases finish
      exact congrArg (fun result => record after (.same (flag result) (flag false))) answer
    cases strict_name equality
    exact ⟨arr,next,after,target,of_decide_eq_true (guarded apart),count,
      Objects.get_iff.mpr got,written⟩
  | _ => cases ok

theorem iteration_read (ok :
    iteration h x src (.compare buf index false) position s = some t) :
    ∃ u arr next after, assign h x (.primitive (.text s)) = some u ∧
      buffer u buf = some arr ∧ src ≠ arr ∧
      postInc u.extra index = some (num position,next) ∧
      Objects.Get hooks.call {u with extra := next} arr (Assign.indexKey position) (.object arr)
        u.nodes.length (.normal (.primitive (.text s)),after) ∧
      t = record after (.same (flag false) (flag false)) := by
  rw [iteration] at ok
  obtain ⟨u,assigned,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,visible,ok⟩ := unpack ok
  obtain ⟨arr,next,after,results⟩ := equal_read node (guarded visible) ok
  exact ⟨u,arr,next,after,assigned,results⟩

theorem Traversal.focus {body : Loop} {front back : List Text}
    (walk : Traversal x src body h position (front ++ s::back) t) :
    ∃ before after, Traversal x src body h position front before ∧
      iteration before x src body (position+front.length) s = some after ∧
      Traversal x src body after (position+front.length+1) back t := by
  induction front generalizing h position with
  | nil => cases walk with | cons first tail => exact ⟨_,_,.done,first,tail⟩
  | cons a as ih =>
    rw [List.cons_append] at walk
    cases walk with
    | cons first tail =>
      obtain ⟨u,v,pre,hit,post⟩ := ih tail
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm position as.length 1]
      exact ⟨u,v,.cons first pre,hit,post⟩
end JsProof.Test262.ObjectCreateTail
