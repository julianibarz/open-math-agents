-- Offline PostgreSQL regression fixture for a scratch database with migrations through 034 applied.
-- Run manually with psql -v ON_ERROR_STOP=1 -f tests/credit-batch.sql; all test data is rolled back.
begin;
insert into oma_private.config(key,value) values ('api_secret', repeat('b',32))
  on conflict(key) do update set value=excluded.value;
do $$
declare
  secret text := repeat('b',32);
  item jsonb := '{"fn":"log","args":{"kind":"formalized","problem":"batch-test","handle":"batch-test","detail":"https://example.test/batch-credit"}}';
  result jsonb;
  before_count bigint;
begin
  begin
    perform oma_verdict_batch('wrong', jsonb_build_array(item));
    raise exception 'accepted wrong secret';
  exception when insufficient_privilege then null;
  end;
  begin
    perform oma_verdict_batch(secret, '[]');
    raise exception 'accepted empty batch' using errcode='P0002';
  exception when raise_exception then null;
  end;
  begin
    perform oma_verdict_batch(secret, (select jsonb_agg(item) from generate_series(1,501)));
    raise exception 'accepted oversized batch' using errcode='P0002';
  exception when raise_exception then null;
  end;
  select count(*) into before_count from oma_events where detail='https://example.test/batch-credit';
  result := oma_verdict_batch(secret, jsonb_build_array(item, '{"fn":"invalid","args":{}}'::jsonb, item));
  if result->0->'body'->>'ok' is distinct from 'true' or result->1->>'status' is distinct from '503' or result->2->'body'->>'ok' is distinct from 'true' then
    raise exception 'wrong per-item outcomes: %',result;
  end if;
  result := oma_verdict_batch(secret, (select jsonb_agg(item) from generate_series(1,500)));
  if jsonb_array_length(result) <> 500 or exists(select 1 from jsonb_array_elements(result) r where r->'body'->>'ok' is distinct from 'true') then
    raise exception '500 item replay failed';
  end if;
  if (select count(*) from oma_events where detail='https://example.test/batch-credit') <> before_count+1 then
    raise exception 'duplicate event on replay';
  end if;
end $$;
rollback;
