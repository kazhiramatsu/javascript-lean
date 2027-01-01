import FlowTypedSpeciesCountCreate

/-! Map constructs before the first callback. Filter reconstructs the
actual count after traversal. Slice instead selects a byte interval and
performs one bulk transfer, with no callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesCountComposition
open TypedSpecies (Memory original customId outputBuffer)
open TypedSpeciesCount
open TypedSpeciesComposition (Code Loop idle)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Prepared)
open ByteConversions (Column)
open Objects.ArrayCallback (Method Invocation)
open Objects.DataViews (Bytes)
open Flow.Linear (machine effect fetch require)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {h t : Memory} {u z : Loop} {fn : Body} {m : Method} {xs : Column}
open TypedSpeciesRegionArgs (capture stored)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpeciesComposition (allocate allocate_iff transfer realizes matches_image)
variable {n needed : Nat} {op : Operation} {ys : Column}

def blit (k : Element) (start count : Nat) : Flow.Linear.Code Bytes Unit :=
  .read fun s => .write (copyWindow s (start*k.bytes) (count*k.bytes)) (.done ())

theorem blit_iff {start count : Nat} {post : Bytes} :
    Flow.Runs machine (blit k start count) mem () post ↔
    post = copyWindow mem (start*k.bytes) (count*k.bytes) ∧ Copied mem k start count post := by
  rw [blit,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  exact ⟨fun ⟨_,eq⟩ => ⟨eq.symm,eq ▸ copied ..⟩,fun ⟨eq,_⟩ => ⟨rfl,eq.symm⟩⟩

def run (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (n : Nat) : Operation → Action Column
  | .mapping fn =>
      (create a k f a.cells.length n).bind fun _ =>
        (gather a k f le mem .map fn).bind (write k le mem n)
  | .keeping fn =>
      (gather a k f le mem .filter fn).bind fun values =>
        (create a k f values.length n).bind fun _ =>
          write k le mem n values
  | .slice first =>
      let values := a.cells.drop first
      (create a k f values.length n).bind fun _ =>
        direct <| (Flow.Linear.isolate mem (blit k first values.length)).bind
          fun _ => .done values

theorem run_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (run a k f le mem n op) (stored,u) xs (t,z) ↔
    Applied a k f le mem n op xs ∧ t = capture (callArgs xs.length) stored ∧ u = z := by
  constructor
  · intro ran
    cases op with
    | mapping fn =>
      rw [run,Flow.Runs.bind_iff] at ran
      obtain ⟨⟨⟩,⟨_,_⟩,made,more⟩ := ran
      obtain ⟨built,rfl,rfl⟩ := create_iff.mp made
      obtain ⟨vs,⟨_,_⟩,visit,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨image,rfl,rfl⟩ := (gather_iff ready).mp visit
      obtain ⟨⟨_,written⟩,rfl,rfl,rfl⟩ := write_iff.mp last
      exact ⟨.mapping built image written,by rw [map_length image],rfl⟩
    | keeping fn =>
      rw [run,Flow.Runs.bind_iff] at ran
      obtain ⟨vs,⟨_,_⟩,visit,more⟩ := ran
      obtain ⟨image,rfl,rfl⟩ := (gather_iff ready).mp visit
      obtain ⟨⟨⟩,⟨_,_⟩,made,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨built,rfl,rfl⟩ := create_iff.mp made
      obtain ⟨⟨_,written⟩,rfl,rfl,rfl⟩ := write_iff.mp last
      exact ⟨.keeping image built written,rfl,rfl⟩
    | slice first =>
      rw [run] at ran
      obtain ⟨⟨⟩,⟨_,_⟩,made,last⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨built,rfl,rfl⟩ := create_iff.mp made
      obtain ⟨copy,same⟩ := direct_iff.mp last
      obtain ⟨⟨⟨⟩,post⟩,_,transfer,done⟩ := Flow.Runs.bind_iff.mp copy
      cases done
      obtain ⟨blitted,eq⟩ := Flow.Linear.isolate_iff.mp transfer
      exact ⟨.slice built (blit_iff.mp blitted).2,eq.symm,same⟩
  · rintro ⟨applied,rfl,rfl⟩
    cases applied with
    | mapping made visited filled =>
      rw [run,Flow.Runs.bind_iff,map_length visited]
      exact ⟨(),(_,u),create_iff.mpr ⟨made,rfl,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨_,(_,u),(gather_iff ready).mpr ⟨visited,rfl,rfl⟩,
          write_iff.mpr ⟨⟨_,filled⟩,rfl,rfl,rfl⟩⟩⟩
    | keeping visited made filled =>
      rw [run,Flow.Runs.bind_iff]
      exact ⟨_,(stored,u),(gather_iff ready).mpr ⟨visited,rfl,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨(),(_,u),create_iff.mpr ⟨made,rfl,rfl⟩,
          write_iff.mpr ⟨⟨_,filled⟩,rfl,rfl,rfl⟩⟩⟩
    | slice made _ =>
      rw [run]
      exact Flow.Runs.bind_iff.mpr ⟨(),(_,u),create_iff.mpr ⟨made,rfl,rfl⟩,
        direct_iff.mpr ⟨Flow.Runs.bind_iff.mpr ⟨((),_),_,
          Flow.Linear.isolate_iff.mpr ⟨blit_iff.mpr ⟨rfl,copied ..⟩,rfl⟩,.done⟩,rfl⟩⟩

end JsProof.Test262.TypedSpeciesCountComposition
