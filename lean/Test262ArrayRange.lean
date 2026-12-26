import Test262ArrayLaws

/-! Distinguish unsupported conversions, ordinary writes, and genuine
RangeError completions. A catch proof retains the heap from the precise
point of failure, before the unreachable Test262Error expression. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

section Length
variable {h final : Realm} {o after : Object} {v : V}

theorem invalid_length_iff :
    changeLength h o v = some .range ↔
      ∃ old x, Arrays.lengthOf o = some (old,true) ∧
        toNumber h v = some x ∧ Arrays.asLength x = none := by
  unfold changeLength
  constructor
  · intro ok
    obtain ⟨⟨old,w⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
    cases w with
    | false => cases tail
    | true =>
      obtain ⟨x,value,result⟩ := Assign.bind_some_iff.mp tail
      refine ⟨old,x,ready,value,?_⟩
      cases number : Arrays.asLength x with
      | none => rfl
      | some n =>
        rw [number] at result
        dsimp only at result
        cases resize : Arrays.resize o old n with
        | mk changed obj => rw [resize] at result; cases changed <;> cases result
  · rintro ⟨old,x,size,val,no⟩
    refine Assign.bind_some_iff.mpr ⟨_,size,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,val,?_⟩
    rw [no]
    rfl

theorem updated_length (ok : changeLength h o v = some (.updated after)) :
    ∃ old x n, Arrays.lengthOf o = some (old,true) ∧ toNumber h v = some x ∧
      Arrays.asLength x = some n ∧ Arrays.resize o old n = (true,after) ∧
      Arrays.lengthOf after = some (n,true) ∧ (Arrays.Fits o old → Arrays.Fits after n) := by
  unfold changeLength at ok
  obtain ⟨⟨old,w⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
  cases w with
  | false => cases tail
  | true =>
    obtain ⟨x,value,result⟩ := Assign.bind_some_iff.mp tail
    cases number : Arrays.asLength x with
    | none => rw [number] at result; cases result
    | some n =>
      rw [number] at result
      dsimp only at result
      cases resize : Arrays.resize o old n with
      | mk changed obj =>
        rw [resize] at result
        cases changed with
        | false => cases result
        | true =>
          cases result
          exact ⟨old,x,n,ready,value,number,resize,
            Arrays.resize_length ((Arrays.asLength_iff _ _).mp number).1 resize,
            fun fits => fits.resize resize⟩

end Length

inductive Range : Realm → Attempt → Realm → Prop where
  | construct : arguments h args = some (vs,next) →
      Arrays.Constructs (some arrayProto) vs none →
      Range h (.construct (.invoke ctor args)) next
  | update {id : ObjectId} {a : Atom} {ready : Realm} : readBase h b = some (id,next) → isArray next id = true →
      a.eval next = some (v,ready) → ready.node id = some o →
      Arrays.lengthOf o = some (old,true) → toNumber ready v = some x →
      Arrays.asLength x = none → Range h (.length b a) ready

variable {h final : Realm}

theorem range_iff (op : Attempt) : op.range h = some final ↔ Range h op final := by
  constructor
  · intro ok
    cases op with
    | construct b =>
      cases b with
      | invoke ctor args =>
        rw [Attempt.range] at ok
        obtain ⟨⟨vs,next⟩,found,result⟩ := Assign.bind_some_iff.mp ok
        dsimp only at result
        cases made : Arrays.construct (some arrayProto) vs with
        | some o => rw [made] at result; cases result
        | none =>
          rw [made] at result
          cases result
          exact .construct found (Arrays.construct_iff.mp made)
      | _ => cases ok
    | length b a =>
      rw [Attempt.range] at ok
      obtain ⟨⟨id,next⟩,base,tail⟩ := Assign.bind_some_iff.mp ok
      dsimp only at tail
      cases array : isArray next id with
      | false => rw [array] at tail; cases tail
      | true =>
        rw [array] at tail
        obtain ⟨_,_,allowed⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨⟨val,ready⟩,arg,rest⟩ := Assign.bind_some_iff.mp allowed
        obtain ⟨o,node,found⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨status,change,done⟩ := Assign.bind_some_iff.mp found
        cases status with
        | updated => cases done
        | range =>
          cases done
          obtain ⟨_,_,size,num,out⟩ := invalid_length_iff.mp change
          exact .update base array arg node size num out
  · intro proof
    cases proof with
    | construct args created =>
      rw [Attempt.range]
      refine Assign.bind_some_iff.mpr ⟨_,args,?_⟩
      dsimp only
      rw [created.run]
      rfl
    | update base array arg node size num out =>
      rw [Attempt.range]
      refine Assign.bind_some_iff.mpr ⟨_,base,?_⟩
      dsimp only
      rw [array]
      refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
      exact Assign.bind_some_iff.mpr ⟨_,arg,
        Assign.bind_some_iff.mpr ⟨_,node,
          Assign.bind_some_iff.mpr ⟨_,invalid_length_iff.mpr ⟨_,_,size,num,out⟩,rfl⟩⟩⟩

theorem Range.deterministic {op : Attempt} {other : Realm}
    (first : Range h op final) (second : Range h op other) : final = other :=
  Option.some.inj (((range_iff _).mpr first).symm.trans ((range_iff _).mpr second))

end JsProof.Test262.ArrayScripts
