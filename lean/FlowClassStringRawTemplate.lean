import FlowClassStringRawFields

/-! Allocate the shell before calling any input expression. An array shell is replaced after all elements have been evaluated. This exposes the index and all intervening allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRaw.RawFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open StringCodes.CodesFlow (inputs_iff reference reference_iff inspect inspect_iff)
open PrimitiveHome (key)
open Values (Text)

def create : Bag → Code V
  | .input x => input x
  | .fields xs => (allocate (proto 0)).bind fun i =>
    (Flow.Series.compile (field i) xs).bind fun _ => .done (.object i)
  | .array xs => (allocate (proto 1)).bind fun i =>
    (Flow.Events.compile input xs).bind fun vs =>
      fetch (Arrays.literal (some 1) (vs.map some)) fun o =>
        .read fun u => .write (u.setNode i o) (.done (.object i))

theorem create_iff {h b v t} : Runs machine (create b) h v t ↔ Created h b v t := by
  constructor
  · intro run
    cases b with
    | input x => rw [Flow.Linear.runs_iff,create,input_effect] at run; exact .input run
    | fields entries =>
      obtain ⟨i,s,alloc,more⟩ := Flow.Linear.joined.mp run
      cases alloc
      obtain ⟨_,w,all,done⟩ := Runs.bind_iff.mp more
      cases done
      exact .fields rfl (h.allocate_fresh _) (fields_iff.mp all)
    | array xs =>
      obtain ⟨i,s,alloc,more⟩ := Flow.Linear.joined.mp run
      cases alloc
      obtain ⟨vs,u,all,done⟩ := Runs.bind_iff.mp more
      rw [Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff] at done
      obtain ⟨o,slots,endState⟩ := done
      cases endState
      have length := (Arrays.literal_length slots).1
      rw [List.length_map] at length
      exact .array rfl (h.allocate_fresh _) (inputs_iff.mp all) slots length
  intro made
  cases made with
  | input got => rw [Flow.Linear.runs_iff,create,input_effect]; exact got
  | fields alloc _ built =>
    exact Flow.Linear.joined.mpr ⟨_,_,congrArg some alloc,
      Runs.bind_iff.mpr ⟨_,_,fields_iff.mpr built,.done⟩⟩
  | array alloc _ inputs slots _ =>
    refine Flow.Linear.joined.mpr ⟨_,_,congrArg some alloc,
      Runs.bind_iff.mpr ⟨_,_,inputs_iff.mpr inputs,?_⟩⟩
    rw [Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨_,slots,rfl⟩

def evaluate : Template → Code V
  | .direct x => input x
  | .wrapper b => (allocate (proto 0)).bind fun i =>
    (create b).bind fun v => (put i Objects.StringRaw.rawKey v).bind fun _ => .done (.object i)

theorem evaluate_iff {h x v t} : Runs machine (evaluate x) h v t ↔ Evaluated h x v t := by
  constructor
  · intro run
    cases x with
    | direct arg => rw [Flow.Linear.runs_iff,evaluate,input_effect] at run; exact .direct run
    | wrapper b =>
      obtain ⟨i,s,alloc,more⟩ := Flow.Linear.joined.mp run
      cases alloc
      obtain ⟨w,u,made,rest⟩ := Runs.bind_iff.mp more
      obtain ⟨_,_,wrote,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨_,read,free,rfl⟩ := put_iff.mp wrote
      exact .wrapper rfl (h.allocate_fresh _) (create_iff.mp made) read free
  intro evaluated
  cases evaluated with
  | direct hit => rw [Flow.Linear.runs_iff,evaluate,input_effect];exact hit
  | wrapper alloc _ made found fresh =>
    exact Flow.Linear.joined.mpr ⟨_,_,congrArg some alloc,
      Runs.bind_iff.mpr ⟨_,_,create_iff.mpr made,Runs.bind_iff.mpr
        ⟨_,_,put_iff.mpr ⟨_,found,fresh,rfl⟩,.done⟩⟩⟩

end JsProof.Test262.StringRaw.RawFlow
