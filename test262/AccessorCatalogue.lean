namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : CataloguePieces := accessorCatalogue% "Case0.body"
def body := proposal.c0.chunk.before (proposal.c1.chunk.before (proposal.c2.chunk.before (proposal.c3.chunk.before (proposal.c4.chunk.before (proposal.c5.chunk.before (proposal.c6.chunk.before (proposal.c7.chunk.before (proposal.c8.chunk.before (proposal.c9.chunk.before (proposal.c10.chunk.before (proposal.c11.chunk.before (proposal.c12.chunk.before (proposal.c13.chunk.before (proposal.c14.chunk.before (proposal.c15.chunk.before (proposal.c16.chunk.before (proposal.c17.chunk.before (proposal.c18.chunk.before (proposal.c19.chunk.before (proposal.c20.chunk.before (proposal.c21.chunk.before (proposal.c22.chunk.before (proposal.c23.chunk.text)))))))))))))))))))))))
def tokens := proposal.c0.chunk.tokens ++ (proposal.c1.chunk.tokens ++ (proposal.c2.chunk.tokens ++ (proposal.c3.chunk.tokens ++ (proposal.c4.chunk.tokens ++ (proposal.c5.chunk.tokens ++ (proposal.c6.chunk.tokens ++ (proposal.c7.chunk.tokens ++ (proposal.c8.chunk.tokens ++ (proposal.c9.chunk.tokens ++ (proposal.c10.chunk.tokens ++ (proposal.c11.chunk.tokens ++ (proposal.c12.chunk.tokens ++ (proposal.c13.chunk.tokens ++ (proposal.c14.chunk.tokens ++ (proposal.c15.chunk.tokens ++ (proposal.c16.chunk.tokens ++ (proposal.c17.chunk.tokens ++ (proposal.c18.chunk.tokens ++ (proposal.c19.chunk.tokens ++ (proposal.c20.chunk.tokens ++ (proposal.c21.chunk.tokens ++ (proposal.c22.chunk.tokens ++ (proposal.c23.chunk.tokens)))))))))))))))))))))))
def program := proposal.c0.tests ++ (proposal.c1.tests ++ (proposal.c2.tests ++ (proposal.c3.tests ++ (proposal.c4.tests ++ (proposal.c5.tests ++ (proposal.c6.tests ++ (proposal.c7.tests ++ (proposal.c8.tests ++ (proposal.c9.tests ++ (proposal.c10.tests ++ (proposal.c11.tests ++ (proposal.c12.tests ++ (proposal.c13.tests ++ (proposal.c14.tests ++ (proposal.c15.tests ++ (proposal.c16.tests ++ (proposal.c17.tests ++ (proposal.c18.tests ++ (proposal.c19.tests ++ (proposal.c20.tests ++ (proposal.c21.tests ++ (proposal.c22.tests ++ (proposal.c23.tests)))))))))))))))))))))))

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem count : (decide (program.length ≤ 96) && !program.isEmpty) = true := by kernel_rfl
theorem scan0 : proposal.c0.chunk.Verified false := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read0 : AccessorCatalogue.Read.Prefix proposal.c0.chunk.tokens proposal.c0.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid0 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c0.tests = true := by kernel_rfl
theorem scan1 : proposal.c1.chunk.Verified proposal.c0.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read1 : AccessorCatalogue.Read.Prefix proposal.c1.chunk.tokens proposal.c1.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid1 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c1.tests = true := by kernel_rfl
theorem scan2 : proposal.c2.chunk.Verified proposal.c1.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read2 : AccessorCatalogue.Read.Prefix proposal.c2.chunk.tokens proposal.c2.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid2 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c2.tests = true := by kernel_rfl
theorem scan3 : proposal.c3.chunk.Verified proposal.c2.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read3 : AccessorCatalogue.Read.Prefix proposal.c3.chunk.tokens proposal.c3.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid3 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c3.tests = true := by kernel_rfl
theorem scan4 : proposal.c4.chunk.Verified proposal.c3.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read4 : AccessorCatalogue.Read.Prefix proposal.c4.chunk.tokens proposal.c4.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid4 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c4.tests = true := by kernel_rfl
theorem scan5 : proposal.c5.chunk.Verified proposal.c4.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read5 : AccessorCatalogue.Read.Prefix proposal.c5.chunk.tokens proposal.c5.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid5 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c5.tests = true := by kernel_rfl
theorem scan6 : proposal.c6.chunk.Verified proposal.c5.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read6 : AccessorCatalogue.Read.Prefix proposal.c6.chunk.tokens proposal.c6.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid6 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c6.tests = true := by kernel_rfl
theorem scan7 : proposal.c7.chunk.Verified proposal.c6.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read7 : AccessorCatalogue.Read.Prefix proposal.c7.chunk.tokens proposal.c7.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid7 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c7.tests = true := by kernel_rfl
theorem scan8 : proposal.c8.chunk.Verified proposal.c7.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read8 : AccessorCatalogue.Read.Prefix proposal.c8.chunk.tokens proposal.c8.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid8 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c8.tests = true := by kernel_rfl
theorem scan9 : proposal.c9.chunk.Verified proposal.c8.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read9 : AccessorCatalogue.Read.Prefix proposal.c9.chunk.tokens proposal.c9.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid9 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c9.tests = true := by kernel_rfl
theorem scan10 : proposal.c10.chunk.Verified proposal.c9.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read10 : AccessorCatalogue.Read.Prefix proposal.c10.chunk.tokens proposal.c10.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid10 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c10.tests = true := by kernel_rfl
theorem scan11 : proposal.c11.chunk.Verified proposal.c10.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read11 : AccessorCatalogue.Read.Prefix proposal.c11.chunk.tokens proposal.c11.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid11 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c11.tests = true := by kernel_rfl
theorem scan12 : proposal.c12.chunk.Verified proposal.c11.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read12 : AccessorCatalogue.Read.Prefix proposal.c12.chunk.tokens proposal.c12.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid12 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c12.tests = true := by kernel_rfl
theorem scan13 : proposal.c13.chunk.Verified proposal.c12.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read13 : AccessorCatalogue.Read.Prefix proposal.c13.chunk.tokens proposal.c13.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid13 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c13.tests = true := by kernel_rfl
theorem scan14 : proposal.c14.chunk.Verified proposal.c13.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read14 : AccessorCatalogue.Read.Prefix proposal.c14.chunk.tokens proposal.c14.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid14 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c14.tests = true := by kernel_rfl
theorem scan15 : proposal.c15.chunk.Verified proposal.c14.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read15 : AccessorCatalogue.Read.Prefix proposal.c15.chunk.tokens proposal.c15.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid15 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c15.tests = true := by kernel_rfl
theorem scan16 : proposal.c16.chunk.Verified proposal.c15.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read16 : AccessorCatalogue.Read.Prefix proposal.c16.chunk.tokens proposal.c16.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid16 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c16.tests = true := by kernel_rfl
theorem scan17 : proposal.c17.chunk.Verified proposal.c16.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read17 : AccessorCatalogue.Read.Prefix proposal.c17.chunk.tokens proposal.c17.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid17 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c17.tests = true := by kernel_rfl
theorem scan18 : proposal.c18.chunk.Verified proposal.c17.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read18 : AccessorCatalogue.Read.Prefix proposal.c18.chunk.tokens proposal.c18.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid18 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c18.tests = true := by kernel_rfl
theorem scan19 : proposal.c19.chunk.Verified proposal.c18.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read19 : AccessorCatalogue.Read.Prefix proposal.c19.chunk.tokens proposal.c19.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid19 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c19.tests = true := by kernel_rfl
theorem scan20 : proposal.c20.chunk.Verified proposal.c19.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read20 : AccessorCatalogue.Read.Prefix proposal.c20.chunk.tokens proposal.c20.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid20 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c20.tests = true := by kernel_rfl
theorem scan21 : proposal.c21.chunk.Verified proposal.c20.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read21 : AccessorCatalogue.Read.Prefix proposal.c21.chunk.tokens proposal.c21.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid21 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c21.tests = true := by kernel_rfl
theorem scan22 : proposal.c22.chunk.Verified proposal.c21.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem read22 : AccessorCatalogue.Read.Prefix proposal.c22.chunk.tokens proposal.c22.tests := by
  unfold AccessorCatalogue.Read.Prefix
  kernel_rfl
theorem valid22 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c22.tests = true := by kernel_rfl
theorem scan23 : proposal.c23.chunk.Finished proposal.c22.chunk.next := by
  unfold FunctionAlias.Chunk.Piece.Finished
  kernel_rfl
theorem read23 : AccessorCatalogue.Read.consume proposal.c23.tests.length proposal.c23.chunk.tokens = some (proposal.c23.tests,[]) := by kernel_rfl
theorem valid23 : AccessorCatalogue.valid AccessorCatalogue.realm 0 AccessorCatalogue.callable proposal.c23.tests = true := by kernel_rfl
theorem evaluated : AccessorCatalogue.Verified false body tokens program :=
  AccessorCatalogue.Part.join (x := proposal.c0) scan0 read0 valid0
     (AccessorCatalogue.Part.join (x := proposal.c1) scan1 read1 valid1
     (AccessorCatalogue.Part.join (x := proposal.c2) scan2 read2 valid2
     (AccessorCatalogue.Part.join (x := proposal.c3) scan3 read3 valid3
     (AccessorCatalogue.Part.join (x := proposal.c4) scan4 read4 valid4
     (AccessorCatalogue.Part.join (x := proposal.c5) scan5 read5 valid5
     (AccessorCatalogue.Part.join (x := proposal.c6) scan6 read6 valid6
     (AccessorCatalogue.Part.join (x := proposal.c7) scan7 read7 valid7
     (AccessorCatalogue.Part.join (x := proposal.c8) scan8 read8 valid8
     (AccessorCatalogue.Part.join (x := proposal.c9) scan9 read9 valid9
     (AccessorCatalogue.Part.join (x := proposal.c10) scan10 read10 valid10
     (AccessorCatalogue.Part.join (x := proposal.c11) scan11 read11 valid11
     (AccessorCatalogue.Part.join (x := proposal.c12) scan12 read12 valid12
     (AccessorCatalogue.Part.join (x := proposal.c13) scan13 read13 valid13
     (AccessorCatalogue.Part.join (x := proposal.c14) scan14 read14 valid14
     (AccessorCatalogue.Part.join (x := proposal.c15) scan15 read15 valid15
     (AccessorCatalogue.Part.join (x := proposal.c16) scan16 read16 valid16
     (AccessorCatalogue.Part.join (x := proposal.c17) scan17 read17 valid17
     (AccessorCatalogue.Part.join (x := proposal.c18) scan18 read18 valid18
     (AccessorCatalogue.Part.join (x := proposal.c19) scan19 read19 valid19
     (AccessorCatalogue.Part.join (x := proposal.c20) scan20 read20 valid20
     (AccessorCatalogue.Part.join (x := proposal.c21) scan21 read21 valid21
     (AccessorCatalogue.Part.join (x := proposal.c22) scan22 read22 valid22
     (AccessorCatalogue.Part.last (x := proposal.c23) scan23 read23 valid23)))))))))))))))))))))))
theorem proved : ∀ strict, AccessorCatalogue.Pass strict (script strict raw) :=
  AccessorCatalogue.pass_both bind comment evaluated count

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
