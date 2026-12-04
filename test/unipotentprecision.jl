using Test, Chevie

@testset "Exact numeric unipotent tables" begin
  @testset "D8 flag count beyond Int64" begin
    W=rootdatum(:pso,16);q=big(2)
    uc=UnipotentClasses(W,2)
    table=GreenTable(uc;q,classes=true)
    row=findfirst(isempty,classinfo(first(table.relgroups)).classwords)
    column=findfirst(c->uc.classes[c[1]].dimBu==nref(W),table.classes)
    # The identity Green value counts flags, independently of the X row sum.
    expected=prod((q^d-1)//(q-1) for d in degrees(W))
    @test expected==big"12651918776970598125"
    @test expected>typemax(Int64)
    @test table.scalar[row,column]==expected
    @test eltype(table.scalar)==BigInt
  end

  @testset "D6 control" begin
    W=rootdatum(:pso,12);q=big(2);uc=UnipotentClasses(W,2)
    green=GreenTable(uc;q,classes=true)
    column=findfirst(c->uc.classes[c[1]].dimBu==nref(W),green.classes)
    row=findfirst(isempty,classinfo(first(green.relgroups)).classwords)
    @test green.scalar[row,column]==prod((q^d-1)//(q-1) for d in degrees(W))
    values=UnipotentValues(uc;q,classes=true)
    @test all(isinteger,values.scalar)
    @test values.classes==green.classes
  end

  @testset "Exact rational and cyclotomic scalars" begin
    uc=UnipotentClasses(rootdatum(:sp,4),3)
    integral=XTable(uc;q=big(3),classes=true)
    @test any(==(root(big(3))),integral.scalar)
    @test eltype(integral.scalar)==Cyc{BigInt}
    # This is an exact formal-parameter evaluation, rather than a finite field.
    rational=XTable(uc;q=big(3)//2,classes=true)
    @test any(==(root(big(3)//2)),rational.scalar)
    @test eltype(rational.scalar)==Cyc{Rational{BigInt}}
    g2=XTable(UnipotentClasses(coxgroup(:G,2),3);q=big(3),classes=true)
    @test any(z->z!=conj(z),g2.scalar)
    @test eltype(g2.scalar)==Cyc{BigInt}
  end
end
