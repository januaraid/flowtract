{{ config(materialized='incremental', unique_key=['k']) }}
SELECT k, v, 'plain' AS branch
FROM {{ source('src', 'x17fr_src') }}
{% if is_incremental() %}
WHERE k >= (SELECT IFNULL(MAX(k), 0) FROM {{ this }})
{% endif %}
