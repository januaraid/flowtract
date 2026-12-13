DECLARE watermark TIMESTAMP DEFAULT TIMESTAMP '2026-01-01';
BEGIN
  SET watermark = (SELECT MAX(occurred_at) FROM `flowtract-fixture.raw.order_events`);
  IF watermark IS NOT NULL THEN
    EXECUTE IMMEDIATE 'SELECT COUNT(*) FROM `flowtract-fixture.raw.order_events` WHERE occurred_at > ?' USING watermark;
  END IF;
END;
