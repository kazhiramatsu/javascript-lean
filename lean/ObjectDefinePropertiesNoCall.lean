import ObjectDescriptorNoCall

/-! Extend call-independence to the enumerable descriptor bag and
the complete Object.defineProperties operation. This also applies
when the commit updates or shadows existing accessor properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.NoCall
variable {S : Type} {h t : Heap S} {test : Heap S → ObjectId → Bool}

private theorem unpack {A B : Type} {f : A → B} {x : Option A} {v : B}
    (ok : x.map f = some v) : ∃ z, x = some z ∧ f z = v := by
  cases x with
  | none => cases ok
  | some z => exact ⟨z,rfl,Option.some.inj ok⟩

theorem transfer_extract (call : Calls S)
    (ok : extract (silent test) n h i k = some (.normal d,t)) :
    extract ⟨call,test⟩ n h i k = some (.normal d,t) := by
  unfold extract at *
  cases seen : h.node i with
  | none => rw [seen] at ok;cases ok
  | some o =>
    rw [seen] at ok
    dsimp only at ok ⊢
    cases own : o.own k with
    | none => rw [own] at ok;exact ok
    | some entry =>
      rw [own] at ok
      cases prop : entry.enumerable with
      | false => simp only [prop,Bool.false_eq_true,ite_false] at ok ⊢;exact ok
      | true =>
        simp only [prop,ite_true,silent] at ok ⊢
        cases read : readDescriptor fail h (.object i) (some entry) with
        | mk c u =>
          rw [read] at ok
          cases c with
          | normal v =>
            rw [transfer_read call read]
            change (toDescriptor (silent test) u n v).map (Outcome.map some) = _ at ok
            change (toDescriptor ⟨call,test⟩ u n v).map (Outcome.map some) = _
            obtain ⟨⟨x,w⟩,hit,done⟩ := unpack ok
            cases x with
            | normal => rw [transfer_descriptor call hit];exact congrArg some done
            | _ => cases done
          | _ => cases ok

theorem transfer_collect (call : Calls S)
    (ok : collect (silent test) n h i ks = some (.normal ds,t)) :
    collect ⟨call,test⟩ n h i ks = some (.normal ds,t) := by
  induction ks generalizing h ds t with
  | nil => exact ok
  | cons k ks ih =>
    rw [collect] at ok ⊢
    cases seen : extract (silent test) n h i k with
    | none => rw [seen] at ok;cases ok
    | some out =>
      obtain ⟨c,u⟩ := out
      rw [seen] at ok
      cases c with
      | normal a =>
        rw [transfer_extract call seen]
        cases a with
        | none => exact ih ok
        | some d =>
          dsimp only at ok ⊢
          obtain ⟨⟨x,w⟩,hit,done⟩ := unpack ok
          cases x with
          | normal => rw [ih hit];exact congrArg some done
          | _ => cases done
      | _ => cases ok

theorem transfer_many (call : Calls S)
    (ok : defineProperties (silent test) h n i src = some (.normal v,t)) :
    DefinesMany ⟨call,test⟩ h n i src (.normal v,t) := by
  cases defineProperties_iff.mp ok with
  | ready node gather writes =>
    exact .ready node (collect_iff.mp (transfer_collect call gather.run)) writes

end JsProof.Objects.Properties.NoCall
